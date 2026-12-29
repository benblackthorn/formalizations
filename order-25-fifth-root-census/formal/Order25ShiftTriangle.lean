module

public import Order25ShiftSlice
import Mathlib.Algebra.Field.ZMod

/-! Describe how the unipotent shift acts on the coefficients of the normal form. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Shift
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Binomial coordinates in degrees 2,3,4; 2!,3!,4! have inverses 3,1,4. -/
@[expose]
def coeff (j : F) : F × F × F :=
  (3*j*(j-1),j*(j-1)*(j-2),4*j*(j-1)*(j-2)*(j-3))

private theorem advance : ∀ j : F,
    (coeff (j+1)).1 = (coeff j).1 + j ∧
    (coeff (j+1)).2.1 = (coeff j).2.1 + (coeff j).1 ∧
    (coeff (j+1)).2.2 = (coeff j).2.2 + (coeff j).2.1 := by decide

variable {A : Type} [AddCommGroup A] [Module F A]

/-- Combine the three entries with binomial weights of degrees two, three and four at j. -/
def table (x : A × A × A) (j : F) : A :=
  (coeff j).1 • x.1 + (coeff j).2.1 • x.2.1 + (coeff j).2.2 • x.2.2

theorem cells (x : A × A × A) :
    table x 0 = 0 ∧ table x 1 = 0 ∧ table x 2 = x.1 ∧
    table x 3 = (3:F) • x.1 + x.2.1 ∧
    table x 4 = x.1 + (4:F) • x.2.1 + x.2.2 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [table,show coeff 0 = (0,0,0) by decide,
    show coeff 1 = (0,0,0) by decide,show coeff 2 = (1,0,0) by decide,
    show coeff 3 = (3,1,0) by decide,show coeff 4 = (1,4,1) by decide,
    zero_smul,one_smul,add_zero]

/-- Evaluate the binomial expansion on each fibre k at the rescaled argument e⁻¹k. -/
def panel (e : F) : (A × A × A) →ₗ[F] (F → A) where
  toFun x k := table x (e⁻¹ * k)
  map_add' x y := by
    funext k
    change table (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2) (e⁻¹*k) = table x (e⁻¹*k) + table y (e⁻¹*k)
    simp only [table,smul_add]
    ac_rfl
  map_smul' a x := by
    funext k
    change table (a • x.1,a • x.2.1,a • x.2.2) (e⁻¹*k) = a • table x (e⁻¹*k)
    have swap (b : F) (y : A) : b • (a • y) = a • (b • y) := by
      rw [← mul_smul,mul_comm b a,mul_smul]
    simp only [table,smul_add]
    rw [swap _ x.1,swap _ x.2.1,swap _ x.2.2]

/-- The unipotent update (x,y,z) ↦ (x + y,y + z,z) of coefficients under a unit shift. -/
@[expose]
def jordan (x : A × A × A) : A × A × A := (x.1+x.2.1,x.2.1+x.2.2,x.2.2)

variable (e : F) (he : e ≠ 0)
include he

theorem at_multiple (x : A × A × A) (j : F) : panel e x (e*j) = table x j := by
  change table x (e⁻¹*(e*j)) = table x j
  rw [← mul_assoc,inv_mul_cancel₀ he,one_mul]

theorem ends (x : A × A × A) : panel e x 0 = 0 ∧ panel e x e = 0 := by
  change table x (e⁻¹*0) = 0 ∧ table x (e⁻¹*e) = 0
  rw [mul_zero,inv_mul_cancel₀ he]
  exact ⟨(cells x).1,(cells x).2.1⟩

theorem distinguish (x y : A × A × A)
    (h : ∀ k : F, panel e x k = panel e y k) : x = y := by
  have read (j : F) : table x j = table y j := by
    rw [← at_multiple e he x j, ← at_multiple e he y j, h]
  obtain ⟨_,_,x₂,x₃,x₄⟩ := cells x
  obtain ⟨_,_,y₂,y₃,y₄⟩ := cells y
  have a : x.1 = y.1 := x₂.symm.trans ((read 2).trans y₂)
  have b : x.2.1 = y.2.1 := by
    have u := read 3
    rw [x₃,y₃,a] at u
    exact add_left_cancel u
  have c := read 4
  rw [x₄,y₄,a,b] at c
  exact Prod.ext a (Prod.ext b (add_left_cancel c))

theorem fit (d : F → A) (h₀ : d 0 = 0) (h₁ : d e = 0) :
    ∃ x : A × A × A, ∀ k, panel e x k = d k := by
  let a := d (e*2)
  let b := d (e*3) - (3:F) • a
  let c := d (e*4) - (a + (4:F) • b)
  let x : A × A × A := (a,b,c)
  refine ⟨x,?_⟩
  intro k
  have choices : ∀ e k : F, e ≠ 0 →
      k = 0 ∨ k = e ∨ k = e*2 ∨ k = e*3 ∨ k = e*4 := by decide
  obtain ⟨_,_,x₂,x₃,x₄⟩ := cells x
  rcases choices e k he with h|h|h|h|h
  · rw [h,(ends e he x).1,h₀]
  · rw [h,(ends e he x).2,h₁]
  · rw [h,at_multiple e he,x₂]
  · rw [h,at_multiple e he,x₃]
    rw [add_comm]
    exact sub_add_cancel _ _
  · rw [h,at_multiple e he,x₄]
    rw [add_comm]
    exact sub_add_cancel _ _

theorem transport (x : A × A × A) (k : F) :
    panel e x (k+e) = panel e (jordan x) k + k • (e⁻¹ • x.1) := by
  change table x (e⁻¹*(k+e)) = table (jordan x) (e⁻¹*k) + k • (e⁻¹ • x.1)
  rw [mul_add,inv_mul_cancel₀ he, ← mul_smul, mul_comm k e⁻¹]
  obtain ⟨a,b,c⟩ := advance (e⁻¹*k)
  simp only [table,jordan,a,b,c,add_smul,smul_add]
  ac_rfl

end Order25.RowIncidence.Geometry.Shift
