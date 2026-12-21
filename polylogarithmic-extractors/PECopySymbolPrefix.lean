module

public import PECopySymbolLabels

public section
noncomputable section

open PolylogExtractors.Mosaic renaming test_map → test_label

/-! # Passing from label events to bounded functions -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem PairTest.bounded (h : PairTest μ a b ε) (z z' : Word k)
    (f : Word n → Word a) (g : Word n → Word b)
    (V : Word a × Word b → ℝ) (l : ∀ i, 0 ≤ V i) (r : ∀ i, V i ≤ 1) :
    (∑ s, μ z s * V (pair f g s)) ≤ (∑ s, μ z' s * V (pair f g s)) + 2*ε := by
  let e := pair f g
  let u := marginalLaw (μ z) e
  let v := marginalLaw (μ z') e
  let P := fun i => v i ≤ u i
  let T := fun i => if P i then (1:ℝ) else 0
  have p : ∑ s, μ z s * T (e s) ≤ (∑ s, μ z' s * T (e s)) + 2*ε := h z z' f g P
  rw [← test_label _ _ T,← test_label (μ z') e T,add_comm,← sub_le_iff_le_add,
    ← sum_sub_distrib] at p
  rw [← test_label _ _ V,← test_label (μ z') (pair f g) V,add_comm,
    ← sub_le_iff_le_add,← sum_sub_distrib]
  refine le_trans (sum_le_sum fun i _ => ?_) p
  rw [← sub_mul,← sub_mul]
  change (u i - v i)*V i ≤ (u i - v i)*T i
  by_cases hi : P i
  · rw [show T i = 1 from ite_eq_left hi]
    exact mul_le_mul_of_nonneg_left (r i) (sub_nonneg.mpr hi)
  rw [show T i = 0 from ite_eq_right hi]
  exact mul_le_mul_of_nonpos_left (l i) (sub_nonpos.mpr (le_of_not_ge hi))

theorem count_pos (e : WordPair n → Word a × Word b) (T : Finset (WordPair n)) (i) :
    0 ≤ count e T i := sum_nonneg fun _ _ => by split <;> norm_num

@[expose] def factor (c T : ℝ) := max 0 (1-T*c^2/3)

theorem factor_unit {T : ℝ} (c : ℝ) (h : 0 ≤ T) : factor c T ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

end Limit

end PolylogExtractors.SplitState

end

/-! ## Discarding negative lower bounds a bin at a time -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem clipped (e : WordPair n → Word a × Word b) (w u : WordPair n → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hw : ∀ s, 0 ≤ w s) (hu : ∀ s, w s ≤ |u s|) (j : Word a × Word b) :
    c/2 * (marginalLaw w e j * factor c (count e (support w) j)) ≤
      avg (fun τ : Signs n => avg fun σ : Signs n => |bilinear (bin e u j) σ τ|) := by
  unfold factor
  rcases le_total 0 (1-count e (support w) j*c^2/3) with h|h
  · rw [max_eq_right h,mul_left_comm]
    exact restricted e w u hc hw hu j
  rw [max_eq_left h,mul_zero,mul_zero]
  exact Avg.nonneg fun _ => Avg.nonneg fun _ => abs_nonneg _

end Limit

end PolylogExtractors.SplitState

end

/-! ## A fixed partition suffices for every reference distribution -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem fixed_bins (n a b : ℕ) :
    ∃ (f : Word n → Word a) (g : Word n → Word b),
      ∀ j, count (pair f g) univ j ≤ (2:ℝ)^(n-a+(n-b)) := by
  obtain ⟨x⟩ := prefix_injection n a
  obtain ⟨y⟩ := prefix_injection n b
  let f := fun i => (x i).1
  let g := fun i => (y i).1
  let v := fun s : WordPair n => ((x s.1).2,(y s.2).2)
  refine ⟨f,g,fun j => ?_⟩
  rw [count,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have r : (univ.filter fun s => pair f g s = j).card ≤
      (univ : Finset (Word (n-a) × Word (n-b))).card := by
    refine card_le_card_of_injOn v (fun _ _ => mem_univ _) ?_
    intro i h k u e
    have t := (mem_filter.mp h).2.trans (mem_filter.mp u).2.symm
    have ht := Prod.mk.inj t
    have he := Prod.mk.inj e
    exact Prod.ext (x.injective (Prod.ext ht.1 he.1))
      (y.injective (Prod.ext ht.2 he.2))
  rw [card_univ,Fintype.card_prod,TV.card,TV.card,← pow_add] at r
  exact_mod_cast r

theorem count_over_messages (D : Decoder n k)
    (ok : ∀ z s, 0 < μ z s → D s = some z)
    (e : WordPair n → Word a × Word b) (j) :
    ∑ z, count e (support (μ z)) j ≤ count e univ j := by
  simp only [count,support,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  rw [sum_eq_single (D s |>.getD 0)]
  · split
    · exact le_rfl
    split <;> norm_num
  · intro z _ h
    rw [ite_eq_right]
    exact fun w => h (by simp [ok z s w])
  simp

end Limit

end PolylogExtractors.SplitState

end

/-! ## Averaging the occupancy under one reference message -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem factor_lower {X : Type} [Fintype X] {u : X → ℝ}
    (h : Source u 0) {τ c : ℝ} (v : X → ℝ) (b : ∑ x, u x * v x ≤ τ) :
    1-c^2/3*τ ≤ ∑ x, u x * factor c (v x) := by
  calc
    _ ≤ 1 - c^2/3*∑ x, u x * v x := sub_le_sub_left
      (mul_le_mul_of_nonneg_left b (by positivity)) _
    _ = ∑ x, u x * (1 - v x*c^2/3) := by
      have e (x) : u x * (1-v x*c^2/3) = u x - c^2/3*(u x*v x) := by ring
      simp only [e,sum_sub_distrib,← mul_sum,h.2.1]
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (h.1 x)

end Limit

end PolylogExtractors.SplitState

end

/-! ## Pairing targets by a nonzero translation -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem joined_count (u v : WordPair n → ℝ) (e : WordPair n → Word a × Word b) (j) :
    count e (support (u + v)) j ≤ count e (support u) j + count e (support v) j := by
  simp only [count,support,sum_filter,Pi.add_apply,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  by_cases y : e s = j
  · rw [ite_eq_left y]
    split_ifs <;> linarith
  simp [y]

theorem pair_choice (W : Word k → ℝ) {q : ℝ} (h : avg W ≤ q) (hk : 1 ≤ k) :
    ∃ z z', z ≠ z' ∧ W z + W z' ≤ 2*q := by
  obtain ⟨r,e⟩ := other hk 0
  let g := Equiv.addRight r
  obtain ⟨z,a⟩ := Avg.below (fun z => W z + W (g z))
  rw [Avg.add,Avg.reindex g W] at a
  have q : z ≠ g z := fun p => e (add_left_cancel ((add_zero z).trans p))
  exact ⟨z,g z,q,by linarith only [a,h]⟩

theorem paired_bins (hμ : ∀ z, Source (μ z) 0) (D : Decoder n k)
    (ok : ∀ z s, 0 < μ z s → D s = some z) (ha : a ≤ n) (hb : b ≤ n) (hk : 1 ≤ k) :
    ∃ (f : Word n → Word a) (g : Word n → Word b) (z z' : Word k), z ≠ z' ∧
      ∑ s, μ 0 s * count (pair f g) (support (μ z + μ z')) (pair f g s) ≤
        2*beta (n+n) k (a+b) := by
  obtain ⟨f,g,h⟩ := fixed_bins n a b
  let e := pair f g
  let W := fun z => ∑ s, μ 0 s * count e (support (μ z)) (e s)
  have r : avg W ≤ beta (n+n) k (a+b) := by
    unfold W
    rw [Avg.sum,beta_eq (Nat.add_le_add ha hb),
      show n+n-(a+b) = n-a+(n-b) by omega]
    refine le_trans ?_ (show (∑ s, μ 0 s * ((2:ℝ)^(n-a+(n-b))/2^k)) = _ by
      rw [← sum_mul,(hμ 0).2.1,one_mul]).le
    refine sum_le_sum fun s _ => ?_
    rw [Avg.cmul]
    refine mul_le_mul_of_nonneg_left ?_ ((hμ 0).1 _)
    rw [avg,TV.card,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right ((count_over_messages D ok e (e s)).trans (h _))
      (by positivity)
  obtain ⟨z,z',v,c⟩ := pair_choice W r hk
  refine ⟨f,g,z,z',v,le_trans ?_ c⟩
  unfold W
  rw [← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (joined_count _ _ _ _) ((hμ 0).1 _)

end Limit

end PolylogExtractors.SplitState

end

/-! ## Using the full mass of both disjoint supports -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem together (hμ : ∀ z, Source (μ z) 0) (D : Decoder n k)
    (ok : ∀ z s, 0 < μ z s → D s = some z) {z z' : Word k} (e : z ≠ z')
    (s : WordPair n) : (μ z + μ z') s = |(μ z - μ z') s| := by
  rw [Pi.add_apply,Pi.sub_apply]
  rcases (hμ z).1 s |>.eq_or_lt with r|r
  · rw [← r,zero_add,zero_sub,abs_neg,abs_of_nonneg ((hμ z').1 _)]
  have v : μ z' s = 0 := disjoint_rows hμ D ok e s.1 s.2 r
  rw [v,add_zero,sub_zero,abs_of_pos r]

theorem PairTest.combined (h : PairTest μ (a+1) (b+1) ε)
    (hμ : ∀ z, Source (μ z) 0) (D : Decoder n k)
    (ok : ∀ z s, 0 < μ z s → D s = some z)
    {z z' : Word k} (w : z ≠ z') {c : ℝ} (hc : 0 ≤ c)
    (f : Word n → Word a) (g : Word n → Word b) :
    c/2 * (∑ s, (μ z + μ z') s * factor c
      (count (pair f g) (support (μ z + μ z')) (pair f g s))) ≤ 4*ε := by
  have p : ∀ s, 0 ≤ (μ z + μ z') s := fun s =>
    add_nonneg ((hμ z).1 s) ((hμ z').1 s)
  have o := Avg.le (fun τ => Avg.le (fun σ => h.bins hμ z z' f g σ τ))
  simp only [Avg.sum] at o
  rw [← test_label (μ z + μ z') (pair f g)
    (fun j => factor c (count (pair f g) (support (μ z + μ z')) j)),mul_sum]
  exact le_trans (sum_le_sum fun j _ => clipped _ _ _ hc p
    (fun s => (together hμ D ok w s).le) j) o

theorem PairTest.paired_inequality (h : PairTest μ (a+1) (b+1) ε)
    (hμ : ∀ z, Source (μ z) 0) (D : Decoder n k)
    (ok : ∀ z s, 0 < μ z s → D s = some z)
    (hk : 1 ≤ k) (ha : a ≤ n) (hb : b ≤ n) (he : 0 ≤ ε) :
    8*ε*(1 - 2*ε - (8*ε)^2/3 * (2*beta (n+n) k (a+b))) ≤ 4*ε := by
  obtain ⟨f,g,z,z',w,r⟩ := paired_bins hμ D ok ha hb hk
  let T := count (pair f g) (support (μ z + μ z'))
  let V := fun j => factor (8*ε) (T j)
  have lower := factor_lower (c := 8*ε) (hμ 0) (fun s => T (pair f g s)) r
  have compare (x) := h.drop.bounded 0 x f g V
    (fun _ => le_max_left _ _) (fun _ => factor_unit _ (count_pos _ _ _))
  have upper := h.combined hμ D ok w (show 0 ≤ 8*ε by positivity) f g
  simp only [Pi.add_apply,add_mul,sum_add_distrib] at upper
  rw [show 8*ε = 8*ε/2*2 by ring]
  -- Use the common lower bound twice, once for each marginal.
  apply le_trans _ upper
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have x := compare z
  have y := compare z'
  unfold V T at x y
  unfold T at lower
  linarith only [lower,x,y]

end Limit

end PolylogExtractors.SplitState

end

/-! ## The eight-bit loss for fixed bins -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem paired_error {β : ℝ} (hp : 0 < ε) (hu : ε ≤ 1/32)
    (hs : 8*ε*(1-2*ε-(8*ε)^2/3 * (2*β)) ≤ 4*ε) :
    1 < 128*ε^2*β := by
  by_contra! hh
  have key : 4 < 8 * (1-2*ε-(8*ε)^2/3 * (2*β)) := by linarith only [hu,hh]
  linarith only [mul_lt_mul_of_pos_right key hp,hs]

theorem paired_bits (he : 1 < 128*(1/(2:ℝ)^m)^2 * beta (n+n) k (a+b)) :
    k+(a+1)+(b+1)+2*m ≤ 2*n+8 := by
  have hpow : (2:ℝ)^(k+(a+b)+2*m) < 2^(n+n+7) := by
    rw [pow_add,pow_add,Nat.mul_comm 2 m,pow_mul,pow_add (2:ℝ) (n+n)]
    unfold beta at he
    field_simp at he
    norm_num
    linarith only [he]
  have hlt : k+(a+b)+2*m < n+n+7 := by
    by_contra! hh
    exact hpow.not_ge (pow_le_pow_right₀ (by norm_num) hh)
  omega

theorem paired_cost (source : ∀ z, Source (μ z) 0) (D : Decoder n k)
    (ok : ∀ z s, 0 < μ z s → D s = some z)
    (hk : 1 ≤ k) (hb : 5 ≤ m) (ha : a ≤ n) (hb' : b ≤ n)
    (event : ∀ z z' (f : Word n → Word (a+1)) (g : Word n → Word (b+1))
      (P : Word (a+1) × Word (b+1) → Prop),
      chance (μ z) (fun s => P (f s.1,g s.2)) ≤
        chance (μ z') (fun s => P (f s.1,g s.2)) + 2*(1/(2:ℝ)^m)) :
    k+(a+1)+(b+1)+2*m ≤ 2*n+8 := by
  have u : 1/(2:ℝ)^m ≤ 1/32 := by
    rw [show (32:ℝ) = 2^5 by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hb)
  have h : PairTest μ (a+1) (b+1) (1/2^m) := event
  exact paired_bits (paired_error (by positivity) u
    (h.paired_inequality source D ok hk ha hb' (by positivity)))

end Limit

end PolylogExtractors.SplitState

end

/-! ## Capacity with an arbitrary reference message -/

section

open Classical Finset
namespace PolylogExtractors.SplitState.Copies

open Limit

variable {n k a b l : ℕ} {μ : Word k → WordPair n → ℝ}

theorem prefix_bound (h : PairTest μ a b (1/2^l)) (source : ∀ z, Source (μ z) 0)
    (D : Decoder n k) (ok : ∀ z s, 0 < μ z s → D s = some z)
    (e : 1/(2:ℝ)^l ≤ 1/16) : k ≤ n-a+(n-b) := by
  obtain ⟨f,g,A,c,v⟩ := prefix_lists D a b
  have hit (z : Word k) : 1 - 2*(1/(2:ℝ)^l) ≤
      chance (μ 0) (fun s => z ∈ A (f s.1,g s.2)) := by
    have w := h z 0 f g (fun i => z ∈ A i)
    rw [certain (A := fun s => z ∈ A (f s.1,g s.2)) (source z) (fun s y =>
      v _ _ (ok _ _ y))] at w
    exact sub_le_iff_le_add.mpr w
  have w := Avg.ge hit
  unfold chance Mosaic.Joint.prob at w
  rw [Avg.sum] at w
  by_contra! small
  have low : 1 - 2*(1/(2:ℝ)^l) ≤ 1/2 := by
    refine w.trans (le_trans ?_ (show (∑ s, μ 0 s * (1/2)) = 1/2 by
      rw [← sum_mul,(source 0).2.1,one_mul]).le)
    refine sum_le_sum fun s _ => ?_
    rw [Avg.cmul]
    refine mul_le_mul_of_nonneg_left ?_ ((source 0).1 _)
    refine (Avg.cong ?_).le.trans ((avg_hit (A (f s.1,g s.2))).le.trans ?_)
    · intro j
      congr 1
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have y := Nat.pow_le_pow_right (n:=2) (by decide) (show n-a+(n-b)+1 ≤ k from small)
    rw [pow_succ] at y
    exact_mod_cast (Nat.mul_le_mul_right 2 (c (f s.1,g s.2))).trans y
  linarith only [low,e]

theorem pair_bound (h : PairTest μ a b (1/2^l)) (source : ∀ z, Source (μ z) 0)
    (D : Decoder n k) (ok : ∀ z s, 0 < μ z s → D s = some z)
    (hk : 1 ≤ k) (hl : 1 ≤ a) (ha : a ≤ b) (hb : b ≤ a+k)
    (e : 1/(2:ℝ)^l ≤ 1/16) : k+a+b+2*l ≤ 2*n+8 := by
  have r := prefix_bound h source D ok e
  by_cases q : l < 5
  · omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  exact paired_cost source D ok hk (not_lt.mp q) (by omega) (by omega) h

end PolylogExtractors.SplitState.Copies

end
