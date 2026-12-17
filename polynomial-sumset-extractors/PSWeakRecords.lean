module

public import PSWeakData
import PSRare
import Mathlib.Algebra.Field.ZMod

/-! Counting the restrictions of affine sections to a common row span. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n a t r l u : ℕ}

private theorem factor_rows (X : Fin l → V a) (hr : spanDim (Set.range X) ≤ r) :
    ∃ (A : V r →ₗ[F] V a) (Y : Fin l → V r), A ∘ Y = X := by
  let U := Submodule.span F (Set.range X)
  have hdim : Module.finrank F U ≤ Module.finrank F (V r) := by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact hr
  obtain ⟨B, hB⟩ := finrank_le_iff_exists_linearMap.mp hdim
  let x (i : Fin l) : U := ⟨X i, Submodule.subset_span (Set.mem_range_self i)⟩
  refine ⟨U.subtype.comp B.leftInverse, B ∘ x, funext fun i => ?_⟩
  exact congrArg U.subtype (B.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hB) (x i))

private abbrev SectionCode (n t r l u : ℕ) :=
  (Fin (r + t) → V n) × (Fin l → V r) × (Fin u → V t × (Fin r → V t)) × V l × V u

private theorem card_sectionCode (n t r l u : ℕ) :
    Fintype.card (SectionCode n t r l u) =
      2 ^ (n * (r + t) + r * l + (r + 1) * t * u + l + u) := by
  simp only [SectionCode, V, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    ← pow_mul, ← pow_add, Nat.add_assoc]
  rw [Nat.add_mul r 1, one_mul, Nat.mul_comm r t, Nat.add_comm (t * r)]

private structure SectionWitness (n t r l u : ℕ) where
  a : ℕ
  T : (V a × V t) ≃ₗ[F] V n
  A : V r →ₗ[F] V a
  Y : Fin l → V r
  G : Fin u → V a →ᵃ[F] V t
  α : V l
  σ : V u
  independent : LinearIndependent F (values 2 ∘ A ∘ Y)

private def SectionWitness.transform (w : SectionWitness n t r l u) :
    (V r × V t) →ₗ[F] V n :=
  w.T.toLinearMap.comp (w.A.prodMap LinearMap.id)

private def SectionWitness.sections (w : SectionWitness n t r l u) (j : Fin u) :
    V r →ᵃ[F] V t :=
  (w.G j).comp w.A.toAffineMap

private def productBasis (r t : ℕ) : Module.Basis (Fin (r + t)) F (V r × V t) :=
  Module.finBasisOfFinrankEq F _ (by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin])

private def SectionWitness.code (w : SectionWitness n t r l u) : SectionCode n t r l u :=
  (w.transform ∘ productBasis r t, w.Y,
    fun j => (w.sections j 0, (w.sections j).linear ∘ Pi.basisFun F (Fin r)), w.α, w.σ)

private def SectionWitness.event (w : SectionWitness n t r l u) (d b : ℕ)
    (f : Coeff n (d + 2)) : Prop :=
  WeakLarge d b w.T (w.A ∘ w.Y) w.G w.α w.σ (eval f)

/-- Equal codes give the same column values in each row, hence the same retained cells.
The restricted transformation then determines every evaluation point. -/
private theorem event_eq_of_code_eq {w z : SectionWitness n t r l u}
    (h : w.code = z.code) (d b : ℕ) : w.event d b = z.event d b := by
  simp only [SectionWitness.code, Prod.mk.injEq] at h
  obtain ⟨hT, hY, hG, hα, hσ⟩ := h
  have transform : w.transform = z.transform :=
    (productBasis r t).ext fun i => congrFun hT i
  have sections (j : Fin u) : w.sections j = z.sections j := by
    obtain ⟨hzero, hlinear⟩ := Prod.mk.inj (congrFun hG j)
    exact AffineMap.ext_linear
      ((Pi.basisFun F (Fin r)).ext fun i => congrFun hlinear i) hzero
  have column (i : Fin l) (j : Fin u) :
      w.G j (w.A (w.Y i)) = z.G j (z.A (z.Y i)) := by
    change w.sections j (w.Y i) = z.sections j (z.Y i)
    rw [sections, hY]
  have point (i : Fin l) (y : V t) : w.T (w.A (w.Y i), y) = z.T (z.A (z.Y i), y) := by
    change w.transform (w.Y i, y) = z.transform (z.Y i, y)
    rw [transform, hY]
  funext f
  simp only [SectionWitness.event, WeakLarge, Function.comp_apply, column, point, hα, hσ]

/-- For lists of span dimension at most `r` with independent quadratic evaluations,
apply the fixed tail bound to one representative per code of restricted maps, rows and signs. -/
theorem weak_record_tail : ∀ d : ℕ, WeakFixedTail d → WeakRecordTail d := by
  intro d fixed n t r l u b q hsize
  let cost := n * (r + t) + r * l + (r + 1) * t * u + l + u
  let code : SectionWitness n t r l u → SectionCode n t r l u := SectionWitness.code
  choose rep hrep using fun c : Set.range code => c.property
  refine rare_cover (fun c => (rep c).event d b) (k := cost + q) ?_ ?_ ?_
  · rintro f ⟨a, T, X, G, α, σ, hr, hind, hlarge⟩
    obtain ⟨A, Y, rfl⟩ := factor_rows X hr
    let w : SectionWitness n t r l u := ⟨a, T, A, Y, G, α, σ, hind⟩
    let c : Set.range code := ⟨w.code, w, rfl⟩
    refine ⟨c, ?_⟩
    rw [event_eq_of_code_eq (w := rep c) (z := w) (hrep c)]
    exact hlarge
  · intro c
    let w := rep c
    exact fixed n w.a t l u b (cost + q) hsize w.T (w.A ∘ w.Y) w.G w.α w.σ w.independent
  · rw [pow_add _ cost q]
    apply Nat.mul_le_mul_right
    exact (Fintype.card_subtype_le _).trans (card_sectionCode n t r l u).le

end PolynomialSums
