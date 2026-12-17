module

public import PSWeakData
public import PSSignData
import Mathlib.Algebra.Field.ZMod
import PSEvalProofs
import PSRare

/-! Interpolation and the sign bound on the retained cells of a fixed rectangle. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n a t u d : ℕ}

section Indicators

private theorem kept_independent (d : ℕ) (Y : Fin u → V t) :
    LinearIndependent F (values d ∘ fun j : ↥(weakKept d Y) => Y j.val) := by
  suffices ∀ S ⊆ weakKept d Y, LinearIndepOn F (values d ∘ Y) (S : Set (Fin u)) from
    this _ (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp only [Finset.coe_empty, linearIndepOn_empty, implies_true]
  | insert j S hj ih =>
    intro hS
    have hj' : j ∉ (S : Set (Fin u)) := fun h => (lt_irrefl j) (hj j h)
    rw [Finset.coe_insert, linearIndepOn_insert (K := F) (f := values d ∘ Y) hj']
    refine ⟨ih (fun _ h => hS (Finset.mem_insert_of_mem h)), ?_⟩
    intro hmem
    apply (Finset.mem_filter.mp (hS (Finset.mem_insert_self j S))).2
    exact Submodule.span_mono (Set.image_mono fun k hk => hj k hk) hmem

private theorem eval_indicator {ι : Type} [DecidableEq ι] {X : ι → V a}
    (hX : LinearIndependent F (values d ∘ X)) (i : ι) :
    ∃ f : Coeff a d, ∀ j, eval f (X j) = if j = i then 1 else 0 := by
  let B := Module.Basis.span hX
  obtain ⟨L, hL⟩ := (B.constr F (fun j => if j = i then (1 : F) else 0)).exists_extend
  let e := Pi.basisFun F (Term a d)
  refine ⟨fun s => L (e s), fun j => ?_⟩
  have h := LinearMap.congr_fun hL (B j)
  rw [LinearMap.comp_apply, Submodule.subtype_apply, B.constr_basis] at h
  have repr := congrArg L (e.sum_repr (values d (X j)))
  rw [map_sum] at repr
  rw [← h, Module.Basis.coe_span_apply, Function.comp_apply, ← repr]
  exact Finset.sum_congr rfl fun s _ => by
    rw [map_smul, smul_eq_mul, mul_comm, Pi.basisFun_repr]
    rfl

end Indicators

private theorem eval_product_on_split (T : (V a × V t) ≃ₗ[F] V n)
    (p : Coeff a 2) (q : Coeff t d) :
    ∃ f : Coeff n (d + 2), ∀ x y, eval f (T (x, y)) = eval p x * eval q y := by
  let first := (LinearMap.fst F (V a) (V t)).comp T.symm.toLinearMap
  let last := (LinearMap.snd F (V a) (V t)).comp T.symm.toLinearMap
  let L : Fin a ⊕ Fin t → V n →ᵃ[F] F
    | .inl i => (AffineMap.proj i : V a →ᵃ[F] F).comp first.toAffineMap
    | .inr j => (AffineMap.proj j : V t →ᵃ[F] F).comp last.toAffineMap
  have term (s : Term a 2) (r : Term t d) :
      ∃ f : Coeff n (d + 2), ∀ x y, eval f (T (x, y)) = mon x s.val * mon y r.val := by
    have bound : (s.val.disjSum r.val).card ≤ d + 2 := by
      rw [Finset.card_disjSum, Nat.add_comm]
      exact Nat.add_le_add r.property s.property
    obtain ⟨f, hf⟩ := exists_eval_prod_affine _ L bound
    refine ⟨f, fun x y => ?_⟩
    rw [hf, Finset.prod_disjSum]
    change mon (T.symm (T (x, y))).1 s.val * mon (T.symm (T (x, y))).2 r.val = _
    rw [T.symm_apply_apply]
  choose f hf using term
  refine ⟨∑ s, p s • ∑ r, q r • f s r, fun x y => ?_⟩
  conv_rhs => unfold eval
  rw [eval_sum_smul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval_sum_smul, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [hf, mul_assoc, mul_left_comm (mon x s.val)]

/-- Products of row and column indicators interpolate arbitrary bits on all retained cells. -/
theorem weak_interpolation : ∀ d : ℕ, WeakInterpolation d := by
  intro d n a t l u T X Y hX w
  let I := Σ i, ↥(weakKept d (Y i))
  let cell (p : I) := T (X p.1, Y p.1 p.2.val)
  have indicator (p : I) : ∃ f : Coeff n (d + 2), ∀ q : I,
      eval f (cell q) = if q = p then 1 else 0 := by
    rcases p with ⟨i, j⟩
    obtain ⟨row, hrow⟩ := eval_indicator hX i
    obtain ⟨col, hcol⟩ := eval_indicator (kept_independent d (Y i)) j
    obtain ⟨f, hf⟩ := eval_product_on_split T row col
    refine ⟨f, ?_⟩
    rintro ⟨k, m⟩
    change eval f (T (X k, Y k m.val)) = _
    rw [hf, hrow]
    simp only [I, Sigma.mk.injEq]
    by_cases hk : k = i
    · subst k
      simp [hcol]
    · simp [hk]
  choose f hf using indicator
  refine ⟨∑ p : I, w p • f p, funext fun q => ?_⟩
  change eval _ (cell q) = w q
  rw [eval_sum_smul]
  simp [hf]

/-- For a fixed record, translating by interpolants gives the independent sign bound. -/
theorem weak_fixed_tail : ∀ d : ℕ, SignTail → WeakInterpolation d → WeakFixedTail d := by
  intro d hsign hinterp n a t l u b q hsize T X G α σ hX
  let Y (i : Fin l) (j : Fin u) := G j (X i)
  let I := Σ i, ↥(weakKept d (Y i))
  have hI : Fintype.card I ≤ l * u := by
    unfold I
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin l, u := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Fintype.card_coe]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin u)
      _ = _ := by simp
  choose lift hlift using fun w : I → F => hinterp n a t l u T X Y hX w
  -- Use the same equality test on the index type as in SignTail.
  let : DecidableEq I := Classical.typeDecidableEq I
  apply rare_translate lift
  intro f
  let cell (p : I) := T (X p.1, Y p.1 p.2.val)
  let shift (p : I) := α p.1 + σ p.2.val + eval f (cell p)
  apply rare_of_imp (hsign I (l * u) b q hI hsize shift) (le := le_rfl)
  intro w hw
  have hcell (p : I) :
      shift p + w p = α p.1 + σ p.2.val + eval (f + lift w) (cell p) := by
    have hp : eval (lift w) (cell p) = w p := congrFun (hlift w) p
    rw [← hp]
    simp only [shift, eval, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_assoc]
  unfold WeakLarge at hw
  simp only [← Finset.sum_coe_sort (weakKept d _)] at hw
  simp only [hcell, I, Fintype.sum_sigma, cell]
  exact hw

end PolynomialSums
