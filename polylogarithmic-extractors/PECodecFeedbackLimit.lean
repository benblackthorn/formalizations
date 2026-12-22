module

public import PECodecLabels

public section
noncomputable section

/-! # Averaging a Euclidean norm -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Limit

variable {X I : Type} [Fintype X] [Fintype I]

theorem euclidean (f : I → X → ℝ) :
    Real.sqrt (∑ x, (avg fun i => |f i x|)^2) ≤
      avg (fun i => Real.sqrt (∑ x, (f i x)^2)) := by
  let u := fun x => avg (fun i => |f i x|)
  let V := ∑ x, (u x)^2
  have hv : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have key (i : I) : ∑ x, u x * |f i x| ≤
      Real.sqrt V * Real.sqrt (∑ x, (f i x)^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    have w := sum_mul_sq_le_sq_mul_sq univ u (fun x => |f i x|)
    have t : 0 ≤ ∑ x, (f i x)^2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow,Real.sq_sqrt hv,Real.sq_sqrt t]
    simpa only [sq_abs] using w
  have h := Avg.mono key
  rw [Avg.sum,Avg.cmul] at h
  simp only [Avg.cmul] at h
  have eq : ∑ x, u x * avg (fun i => |f i x|) = Real.sqrt V * Real.sqrt V := by
    rw [Real.mul_self_sqrt hv]
    simp only [V,u,sq]
  rw [eq] at h
  rcases hv.eq_or_lt with e|e
  · change Real.sqrt V ≤ _
    rw [← e,Real.sqrt_zero]
    exact Avg.nonneg fun _ => Real.sqrt_nonneg _
  exact le_of_mul_le_mul_left h (Real.sqrt_pos.mpr e)

end Limit

end PolylogExtractors.SplitState

end

/-! ## Two independent sign vectors test a rectangle -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Limit
variable {n : ℕ}

/-- Boolean labels choosing one sign for each local n-bit state. -/
abbrev Signs (n : ℕ) := Word n → Bool

/-- Interpret a true label as +1 and a false label as −1. -/
@[expose] def parity (σ : Signs n) (x : Word n) : ℝ := if σ x then 1 else -1

/-- Sum the weights on state pairs against the product of two local signs. -/
@[expose] def bilinear (c : WordPair n → ℝ) (σ τ : Signs n) :=
  ∑ s, c s * parity τ s.2 * parity σ s.1

theorem rad_word (u : Word n → ℝ) :
    Real.sqrt ((∑ x, u x ^ 2) / 3) ≤ avg (fun τ : Signs n => |∑ x, u x * parity τ x|) := by
  have h := rad_mean_lower u
  rw [Subsingleton.elim (fun x y : Word n => propDecidable (x = y))
    (inferInstance : DecidableEq (Word n))] at h
  exact h

theorem two_signs (c : WordPair n → ℝ) :
    Real.sqrt ((∑ s, c s ^ 2) / 9) ≤
      avg (fun τ : Signs n => avg fun σ : Signs n => |bilinear c σ τ|) := by
  let f := fun (τ : Signs n) (x : Word n) => ∑ y, c (x,y) * parity τ y
  have v (x) : (∑ y, c (x,y) ^ 2) / 3 ≤ (avg fun τ => |f τ x|)^2 := by
    have q : 0 ≤ (∑ y, c (x,y)^2) / 3 :=
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    exact (Real.sq_sqrt q).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (rad_word (fun y => c (x,y))) 2)
  have w := Real.sqrt_le_sqrt (sum_le_sum (s := univ) fun x _ => v x)
  rw [← sum_div,← Fintype.sum_prod_type (fun s => c s ^ 2)] at w
  have h := div_le_div_of_nonneg_right (w.trans (euclidean f)) (Real.sqrt_nonneg 3)
  rw [← Real.sqrt_div (by exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)),
    show ∀ x : ℝ, x / 3 / 3 = x / 9 from fun x => by ring,← Avg.div] at h
  refine h.trans (Avg.mono ?_)
  intro τ
  rw [← Real.sqrt_div (show 0 ≤ ∑ x, (f τ x)^2 from sum_nonneg fun _ _ => sq_nonneg _)]
  refine (rad_word (f τ)).trans ?_
  simp only [bilinear,avg,Fintype.sum_prod_type,f,parity,sum_mul,le_refl]

end Limit

end PolylogExtractors.SplitState

end

/-! ## A support-sensitive estimate for two sign vectors -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Limit

theorem square_lower {n : ℕ} (a w : WordPair n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ y, 0 ≤ w y) (hwa : ∀ y, w y ≤ |a y|) :
    c / 2 * (1 - ((univ.filter fun y => 0 < w y).card : ℝ) * c ^ 2 / 3) *
      (∑ y, w y) ≤ avg (fun τ : Signs n => avg fun σ : Signs n => |bilinear a σ τ|) := by
  refine le_trans ?_ (two_signs a)
  convert support_estimate (r := 9) (by norm_num) a w
    (c := c/3) (by positivity) hw hwa using 1
  ring

end Limit

end PolylogExtractors.SplitState

end

/-! ## Comparison of two messages on the same labels -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem complement {X : Type} [Fintype X] {u : X → ℝ} (a : Source u 0)
    (P : X → Prop) : chance u (fun x => ¬ P x) = 1 - chance u P :=
  eq_sub_iff_add_eq.mpr (Mosaic.Joint.prob_compl a P)

theorem Labels.event (h : Labels μ a b ε) (hμ : ∀ z, Source (μ z) 0)
    (z z' : Word k) (f : Word n → Word a) (g : Word n → Word b)
    (P : Word a × Word b → Prop) :
    chance (μ z) (fun s => P (f s.1,g s.2)) ≤
      chance (μ z') (fun s => P (f s.1,g s.2)) + 2*ε := by
  obtain ⟨R,w⟩ := h f g
  have c := w z' (fun s => ¬P s)
  change chance (μ z') (fun s => ¬P (f s.1,g s.2)) ≤
    chance (independent n) (fun s => ¬(P ∘ R) s) + ε at c
  rw [complement (hμ z') (fun s => P (f s.1,g s.2)),
    complement (independent_source n) (P ∘ R)] at c
  linarith only [c,w z P]

theorem Labels.score (h : Labels μ a b ε) (hμ : ∀ z, Source (μ z) 0)
    (z z' : Word k) (f : Word n → Word a) (g : Word n → Word b)
    (P : Word a × Word b → Prop) :
    ∑ s, (μ z s - μ z' s) * sign (P (f s.1,g s.2)) ≤ 4*ε :=
  (event_iff_score (hμ z) (hμ z') (fun s => P (f s.1,g s.2)) ε).mp
    (h.event hμ z z' f g P)

end Limit

end PolylogExtractors.SplitState

end

/-! ## Testing signed rows and the mass shared with one reference message -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem Labels.signed (h : Labels μ n (a+1) ε) (hμ : ∀ z, Source (μ z) 0)
    (z z' : Word k)
    (g : Word n → Word a) (σ : Word n → Bool) :
    ∑ x, ∑ j, |gap μ z z' g σ x j| ≤ 4*ε :=
  signed_of_test z z' (fun send P => h.score hμ z z' id send (fun s => P s.1 s.2)) g σ

theorem Labels.overlap_mass (h : Labels μ n ℓ ε) (hμ : ∀ z, Source (μ z) 0)
    (z : Word k) : 1 - 2*ε ≤ ∑ x, overlap μ z x :=
  overlap_of_event hμ z fun P => h.event hμ z 0 id (fun _ => 0) (fun s => P s.1)

end Limit

end PolylogExtractors.SplitState

end

/-! ## Signs and simultaneous labels for the two states -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

/-- Pair the labels computed independently on the two states. -/
@[expose] def pair (f : Word n → Word a) (g : Word n → Word b) (s : WordPair n) :=
  (f s.1,g s.2)

/-- Prepend the local sign bit to the transmitted label. -/
@[expose] def send (f : Word n → Word a) (σ : Signs n) (x : Word n) : Word (a+1) :=
  prepend (if σ x then 1 else 0) (f x)

/-- Accept if sign-bit agreement matches nonnegativity of V on the two labels. -/
@[expose] def testPair (V : Word a × Word b → ℝ) (q : Word (a+1) × Word (b+1)) :=
  ((q.2 0 = 1 ↔ q.1 0 = 1) ↔ 0 ≤ V ((fun i => q.1 i.succ),(fun j => q.2 j.succ)))

theorem pair_sign (f : Word n → Word a) (g : Word n → Word b) (σ τ : Signs n)
    (V : Word a × Word b → ℝ) (s : WordPair n) :
    sign (testPair V (send f σ s.1,send g τ s.2)) =
      parity τ s.2 * parity σ s.1 * orientation (V (pair f g s)) := by
  have e : (fun i : Fin a => (send f σ s.1) i.succ) = f s.1 := by funext i; rfl
  have d : (fun i : Fin b => (send g τ s.2) i.succ) = g s.2 := by funext i; rfl
  have x : send f σ s.1 0 = if σ s.1 then 1 else 0 := rfl
  have y : send g τ s.2 0 = if τ s.2 then 1 else 0 := rfl
  simp only [testPair,e,d,x,y,pair,parity]
  by_cases hs : σ s.1 = true <;> by_cases ht : τ s.2 = true <;>
    by_cases hv : 0 ≤ V (f s.1,g s.2) <;> simp [hs,ht,hv,orientation,sign]

/-- Restrict the signed weight to pairs carrying label j, setting other weights to zero. -/
@[expose] def bin (e : WordPair n → Word a × Word b) (w : WordPair n → ℝ)
    (j : Word a × Word b) (s : WordPair n) := if e s = j then w s else 0

theorem transfer (e : WordPair n → Word a × Word b) (w : WordPair n → ℝ)
    (σ τ : Signs n) (V : Word a × Word b → ℝ) :
    ∑ j, bilinear (bin e w j) σ τ * V j =
      ∑ s, w s * (parity τ s.2 * parity σ s.1 * V (e s)) := by
  simp only [bilinear,bin,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [mul_assoc]

end Limit

end PolylogExtractors.SplitState

end

/-! ## Signed discrepancy across all pairs of labels -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

/-- Set of state pairs having strictly positive weight. -/
@[expose] def support (w : WordPair n → ℝ) := univ.filter fun s => 0 < w s

/-- Number of pairs in T labeled j, viewed as a real number. -/
@[expose] def count (e : WordPair n → Word a × Word b) (T : Finset (WordPair n))
    (j : Word a × Word b) : ℝ := ∑ s ∈ T, if e s = j then 1 else 0

theorem restricted (e : WordPair n → Word a × Word b) (w u : WordPair n → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hw : ∀ s, 0 ≤ w s) (hu : ∀ s, w s ≤ |u s|) (j : Word a × Word b) :
    marginalLaw w e j * (c / 2 * (1 - count e (support w) j * c^2 / 3)) ≤
      avg (fun τ : Signs n => avg fun σ : Signs n => |bilinear (bin e u j) σ τ|) := by
  have l : ∀ s, 0 ≤ bin e w j s := by
    intro s
    by_cases h : e s = j <;> simp [bin,h,hw]
  have v : ∀ s, bin e w j s ≤ |bin e u j s| := by
    intro s
    by_cases h : e s = j <;> simp [bin,h,hu]
  have h := square_lower _ _ hc l v
  have b' : (univ.filter fun s => 0 < bin e w j s) = (support w).filter fun s => e s = j := by
    ext s
    rw [mem_filter,mem_filter,support,mem_filter]
    by_cases d : e s = j <;> simp [bin,d]
  have l' : marginalLaw w e j = ∑ s, bin e w j s := by
    refine sum_congr rfl fun s _ => ?_
    by_cases d : e s = j <;> simp [bin,d]
  rw [mul_comm,l',count,← sum_filter,sum_const,nsmul_eq_mul,mul_one,← b']
  exact h

end Limit

end PolylogExtractors.SplitState

end

/-! # Lists of possible messages after arbitrary length prefixes -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem prefix_injection (n a : ℕ) :
    Nonempty (Word n ↪ (Word a × Word (n-a))) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod,TV.card,TV.card,TV.card,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem prefix_lists (D : Decoder n k) (a b : ℕ) :
    ∃ (f : Word n → Word a) (g : Word n → Word b) (A : Word a × Word b → Finset (Word k)),
      (∀ i, (A i).card ≤ 2^(n-a+(n-b))) ∧
      ∀ (s : WordPair n) z, D s = some z → z ∈ A (f s.1,g s.2) := by
  obtain ⟨e⟩ := prefix_injection n a
  obtain ⟨q⟩ := prefix_injection n b
  let fill (i : Word a × Word b) (j : Word (n-a) × Word (n-b)) :=
    (Function.invFun e (i.1,j.1), Function.invFun q (i.2,j.2))
  refine ⟨fun x => (e x).1,fun y => (q y).1,fun i => options D (fill i),?_,?_⟩
  · intro i
    exact (size_options _ _).trans (by rw [Fintype.card_prod,TV.card,TV.card,pow_add])
  · intro s z h
    apply possible (i := ((e s.1).2,(q s.2).2))
    simpa only [fill,Prod.mk.eta,Function.leftInverse_invFun e.injective _,
      Function.leftInverse_invFun q.injective _] using h

theorem Labels.capacity (h : Labels μ a b ε)
    (hμ : ∀ z, Source (μ z) 0) (D : Decoder n k)
    (ok : ∀ z s, 0 < μ z s → D s = some z) :
    1-ε ≤ 2^(n-a+(n-b)) / (2:ℝ)^k := by
  obtain ⟨f,g,A,c,v⟩ := prefix_lists D a b
  obtain ⟨R,u⟩ := h f g
  have e (z : Word k) : 1-ε ≤ chance (independent n) (fun s => z ∈ A (R s)) := by
    have w := u z (fun i => z ∈ A i)
    rw [certain (A := fun s => z ∈ A (f s.1,g s.2)) (hμ z) (fun s y =>
      v _ _ (ok _ _ y))] at w
    exact sub_le_iff_le_add.mpr w
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    hit_capacity (C := 2^(n-a+(n-b))) (independent_source n) (fun s => A (R s)) e
      (fun s => c (R s))

end Limit

end PolylogExtractors.SplitState

end

/-! ## The remaining unreported coordinates must contain a whole message -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem length_of_capacity (he : ε ≤ 1/4) (h : 1-ε ≤ 2^m / (2:ℝ)^k) : k ≤ m := by
  by_contra! hh
  have c := (le_div_iff₀ (by positivity)).mp h
  have v : (2:ℝ)^(m+1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) hh
  rw [pow_succ] at v
  have w : 0 < (2:ℝ)^k := by positivity
  linarith only [c,v,mul_le_mul_of_nonneg_right he w.le,w]

theorem Labels.remaining (h : Labels μ a b ε)
    (hμ : ∀ z, Source (μ z) 0) (D : Decoder n k)
    (ok : ∀ z s, 0 < μ z s → D s = some z) (he : ε ≤ 1/4) :
    k ≤ n-a+(n-b) :=
  length_of_capacity he (h.capacity hμ D ok)

theorem Labels.room (h : Labels μ a b ε)
    (hμ : ∀ z, Source (μ z) 0) (D : Decoder n k)
    (ok : ∀ z s, 0 < μ z s → D s = some z) (he : ε ≤ 1/4)
    (hk : 1 ≤ k) (ha : a ≤ b) (hb : b ≤ a+k) :
    k+a+b ≤ 2*n := by
  have c := h.remaining hμ D ok he
  omega

end Limit

end PolylogExtractors.SplitState

end

/-! ## The two label budgets for a batch -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {p : Params} {d : Bool} {t : ℕ} {μ : Word p.m → WordPair p.n → ℝ}
    {D : Decoder p.n p.m}

theorem Safe.batch (A : Alphabet p D) (r u : ℕ) (a : Safe p false (r+u) μ D) :
    Labels (μ ∘ A.target) (p.ℓ+r*(p.m-1)) (p.ℓ+u*(p.m-1)) (1/2^p.b) := by
  intro f g
  let e := pack p.ℓ r (p.m-1)
  let q := pack p.ℓ u (p.m-1)
  let L : WordPair p.n → WordPair p.ℓ := fun s => ((e (f s.1)).1,(q (g s.2)).1)
  have l : Protocol p.ℓ p.ℓ L :=
    .respond (fun y => (q (g y)).1) (fun _ x => (e (f x)).1)
  let X := fun i : Fin r => A.sendX (fun x => (e (f x)).2 i)
  let Y := fun i : Fin u => A.sendY (fun y => (q (g y)).2 i)
  obtain ⟨F,h,k⟩ := fixed_calls (ℓ := p.ℓ) D (Fin.append X Y)
  let J := fun (w : WordPair p.ℓ) (v : Fin (r+u) → Report p.m) =>
    (e.symm (w.1,fun i => A.read (v (Fin.castAdd u i))),
     q.symm (w.2,fun i => A.read (v (Fin.natAdd r i))))
  refine ⟨_,a.labels A f g (fun s => J (L s) (history D F (L s) s (r+u))) ?_ ?_⟩
  · intro i s h'
    apply Prod.ext
    · apply (Equiv.symm_apply_eq e).mpr
      refine Prod.ext rfl (funext fun j => ?_)
      simp only [k,Fin.append_left,X,A.getX _ h']
    · apply (Equiv.symm_apply_eq q).mpr
      refine Prod.ext rfl (funext fun j => ?_)
      simp only [k,Fin.append_right,Y,A.getY _ h']
  · intro P
    exact ⟨L,l,F,Or.inr h,fun w v => P (J w v),fun _ => Iff.rfl⟩

end Limit

end PolylogExtractors.SplitState

end

/-! ## The row estimate for the last request -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem Labels.inequality (h : Labels μ n (a+1) ε)
    (hμ : ∀ z, Source (μ z) 0) (D : Decoder n k)
    (ok : ∀ z s, 0 < μ z s → D s = some z)
    (hm : 1 ≤ k) (he : 0 ≤ ε) :
    6*ε * (1 - 2*ε - (4*ε)^2*(1 + 2*beta n k (a+1))) ≤ 4*ε :=
  signed_inequality (h.signed hμ) (h.overlap_mass hμ) hμ D ok hm he

end Limit

end PolylogExtractors.SplitState

end

/-! ## The last request can test a label against the full left state -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {p : Params} {d : Bool} {t : ℕ} {μ : Word p.m → WordPair p.n → ℝ}
    {D : Decoder p.n p.m}

theorem Safe.feedback (a : Safe p true (t+1) μ D) (A : Alphabet p D) :
    Labels (μ ∘ A.target) p.n (p.ℓ+t*(p.m-1)) (1/2^p.b) := by
  intro f g
  let e := pack p.ℓ t (p.m-1)
  let L : WordPair p.n → WordPair p.ℓ := fun s => (0,(e (g s.2)).1)
  have l : Protocol p.ℓ p.ℓ L := .respond (fun y => (e (g y)).1) (fun _ _ => 0)
  let Y := fun i : Fin t => A.sendY (fun y => (e (g y)).2 i)
  obtain ⟨F,_,h⟩ := fixed_calls (ℓ := p.ℓ) D Y
  let J := fun (w : WordPair p.ℓ) (v : Fin t → Report p.m) =>
    e.symm (w.2,fun i => A.read (v i))
  refine ⟨_,a.labels A f g (fun s => (f s.1,J (L s) (history D F (L s) s t))) ?_ ?_⟩
  · intro i s h'
    refine Prod.ext rfl ((Equiv.symm_apply_eq e).mpr (Prod.ext rfl (funext fun j => ?_)))
    simp only [h,Y,A.getY _ h']
  · intro P
    let C := fun w v => (flip (fun x => P (f x,J w v)),(id : Word p.n → Word p.n))
    refine ⟨L,l,appendCall F C,Or.inl rfl,fun _ v => v 0 = none,?_⟩
    intro s
    simp only [append_after,Fin.cons_zero,C,same_iff,unchanged a.positive,id_eq,and_true,
      Function.comp_apply]

end Limit

end PolylogExtractors.SplitState

end

/-! ## The converse with feedback -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem Labels.feedback_bound (h : Labels μ n b (1/2^m))
    (hμ : ∀ z, Source (μ z) 0) (D : Decoder n k)
    (ok : ∀ z s, 0 < μ z s → D s = some z)
    (hk : 1 ≤ k) (hb : 1 ≤ b) (he : 1/(2:ℝ)^m ≤ 1/4) :
    k+b+2*m ≤ n+7 := by
  by_cases e : m < 4
  · have c := h.remaining hμ D ok he
    omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have f : 1/(2:ℝ)^m ≤ 1/16 := by
    rw [show (16:ℝ) = 2^4 by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (not_lt.mp e))
  exact power_bound (small_error (by positivity) f (h.inequality hμ D ok hk (by positivity)))

theorem Safe.with_feedback {p : Params} {ν : Word p.m → WordPair p.n → ℝ}
    {D : Decoder p.n p.m} (v : Safe p true t ν D) :
    t*p.m+p.ℓ+2*p.b ≤ p.n+t+7 := by
  have e := v.steps
  have c := v.message
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨A⟩ := v.alphabet
    have l : 1 ≤ t*(p.m-1) := Nat.mul_pos (by omega) (by omega)
    have h := (v.feedback A).feedback_bound (fun z => v.source (A.target z))
      A.restrictD (A.restrict_ok v) (by omega) (by omega) v.quarter
    have u : t*(p.m-1)+t = t*p.m := by
      rw [← Nat.mul_succ,show (p.m-1).succ=p.m by omega]
    rw [Nat.succ_mul]
    omega

end Limit

end PolylogExtractors.SplitState

end
