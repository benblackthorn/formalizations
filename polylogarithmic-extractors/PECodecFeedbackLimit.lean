module

public import PECodecSquareScore

public section
noncomputable section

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
  have w := Avg.ge e
  unfold chance Mosaic.Joint.prob at w
  rw [Avg.sum] at w
  have m := independent_source n
  refine w.trans (le_trans ?_ (show (∑ i, independent n i * (2^(n-a+(n-b))/(2:ℝ)^k)) =
    2^(n-a+(n-b))/(2:ℝ)^k by rw [← sum_mul,m.2.1,one_mul]).le)
  refine sum_le_sum fun x _ => ?_
  rw [Avg.cmul]
  refine mul_le_mul_of_nonneg_left ?_ (m.1 _)
  refine (Avg.cong ?_).le.trans ((avg_hit (A (R x))).le.trans ?_)
  · intro j
    congr 1
  exact div_le_div_of_nonneg_right (by exact_mod_cast c (R x)) (by positivity)

end Limit

end PolylogExtractors.SplitState

end

/-! ## The remaining unreported coordinates must contain a whole message -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem Labels.remaining (h : Labels μ a b ε)
    (hμ : ∀ z, Source (μ z) 0) (D : Decoder n k)
    (ok : ∀ z s, 0 < μ z s → D s = some z) (he : ε ≤ 1/4) :
    k ≤ n-a+(n-b) := by
  by_contra! hh
  have c := (le_div_iff₀ (by positivity)).mp (h.capacity hμ D ok)
  have v : (2:ℝ)^(n-a+(n-b)+1) ≤ 2^k :=
    pow_le_pow_right₀ (by norm_num) hh
  rw [pow_succ] at v
  have w : 0 < (2:ℝ)^k := by positivity
  linarith only [c,v,mul_le_mul_of_nonneg_right he w.le,w]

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
