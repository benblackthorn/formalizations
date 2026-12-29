module

public import Cyc22ZeroRepeatPhysicalPairQuartic

import Mathlib.Data.Fin.VecNotation

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Polynomial
open scoped BigOperators
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  (OmittedFive level)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The actual N pairs are 01, 02, 12; omitted keys are 2, 1, 0 respectively. -/
@[expose] def pairLeft (N : Fin 3 → F) : Fin 3 → F := ![N 0,N 0,N 1]
/-- Right endpoint for each of the three choices of a pair. -/
@[expose] def pairRight (N : Fin 3 → F) : Fin 3 → F := ![N 1,N 2,N 2]
/-- Residue left out of each pair in reverse index order. -/
@[expose] def pairOmit (N : Fin 3 → F) : Fin 3 → F := ![N 2,N 1,N 0]

private theorem omittedRead (N : Fin 3 → F) (p : Fin 3) :
    pairLeft N p+pairRight N p = (∑ k, N k)-pairOmit N p := by
  rw [Fin.sum_univ_three]
  fin_cases p
  · change N 0 + N 1 = N 0 + N 1 + N 2 - N 2
    ring
  · change N 0 + N 2 = N 0 + N 1 + N 2 - N 1
    ring
  · change N 1 + N 2 = N 0 + N 1 + N 2 - N 0
    ring

/-- Identifies the original physical ordered keys with the centered node
records used by actual long coefficient extraction. It contains no claimed
coefficient, leading-scale equality, or moments. -/
structure OrderedThreeFrame (z : Fin 5 → F) (H N : Fin 3 → F) (o oC eps : F) where
  /-- Five omitted row residues represented in the ordered frame. -/
  rowSet : Finset K
  /-- Chosen ordering of the five omitted row residues. -/
  r : OmittedFive rowSet
  cardR : rowSet.card = 5
  row_zero : ∑ k, centeredKeys z o k = 0
  row_read : r.t = centeredKeys z o
  epsSign : eps = 1 ∨ eps = -1
  omittedOutside : ∀ p, pairOmit N p ∉ level oC eps
  /-- Center of the long column labels for each pair. -/
  means : Fin 3 → F
  /-- Orderings of the five complementary column sites left by each deletion. -/
  c : ∀ p, OmittedFive ((level oC eps)ᶜ.erase (pairOmit N p))
  col_zero : ∀ p, ∑ k,
    centeredKeys (pairedLongLabels H (pairLeft N p) (pairRight N p)) (means p) k = 0
  col_read : ∀ p, (c p).t =
    centeredKeys (pairedLongLabels H (pairLeft N p) (pairRight N p)) (means p)

namespace OrderedThreeFrame

variable {z : Fin 5 → F} {H N : Fin 3 → F} {o oC eps : F}
variable (R : OrderedThreeFrame z H N o oC eps)

/-- Long column labels centered at the mean for the selected pair. -/
@[expose] def L (p : Fin 3) : Fin 5 → F :=
  centeredKeys (pairedLongLabels H (pairLeft N p) (pairRight N p)) (R.means p)
/-- Scaled displacement of the omitted residue from the column center. -/
@[expose] def a (N : Fin 3 → F) (oC : F) (δ : F) (p : Fin 3) : F :=
  δ*(pairOmit N p-oC)
/-- Signed gap of the selected pair multiplied by the row displacement. -/
@[expose] def h (N : Fin 3 → F) (y : F) (p : Fin 3) : F :=
  y*(pairLeft N p-pairRight N p)
/-- Common phase shift formed from the row and column totals. -/
def g (H N : Fin 3 → F) (o oC : F) (δ : F) : F := 200+o*(∑ k, H k)-δ*(∑ k, N k)+δ*oC

/-- Literal signed Vandermonde leading weight; there is no division by it. -/
@[expose] noncomputable def w (y : F) (p : Fin 3) : F :=
  4*centeredLeading (centeredKeys z o) (R.L p)*(-2*h N y p)

/-- Product of the two centered second symmetric sums. -/
@[expose] def b₂ (p : Fin 3) : F := centeredE2 (centeredKeys z o)*centeredE2 (R.L p)
/-- Negative twice the product of the centered third symmetric sums. -/
@[expose] def b₃ (p : Fin 3) : F := (-2)*centeredE3 (centeredKeys z o)*centeredE3 (R.L p)
/-- Negated fourth symmetric row sum times the fourth power of the omitted displacement. -/
@[expose] def b₄ (p : Fin 3) : F := -R.r.e4*(pairOmit N p-oC)^4

/-- Quadratic correction combining symmetric sums and the two squared shifts. -/
@[expose] def q₂ (δ y : F) (p : Fin 3) : F := R.b₂ p+(a N oC δ p)^2/2+(h N y p)^2/6
/-- Cubic correction combining the lower symmetric terms and phase shifts. -/
@[expose] def q₃ (δ y : F) (p : Fin 3) : F :=
  R.b₃ p+R.b₂ p*a N oC δ p+(a N oC δ p)^3/6+a N oC δ p*(h N y p)^2/6
/-- Fourth-order correction for the three-pair exponential expansion. -/
@[expose] def q₄ (δ y : F) (p : Fin 3) : F :=
  R.b₄ p+R.b₃ p*a N oC δ p+R.b₂ p*((a N oC δ p)^2/2+(h N y p)^2/6)+
    (a N oC δ p)^4/24+(a N oC δ p)^2*(h N y p)^2/12+(h N y p)^4/120

/-- Paired exponential term evaluated at the two shifted row coordinates. -/
noncomputable def physical (z : Fin 5 → F) (H N : Fin 3 → F) (o : F) (δ y : F) (p : Fin 3) : F[X] :=
  expPairMainAfter z H (o+δ+y) (o+δ-y) (pairLeft N p) (pairRight N p)

theorem grades (δ y : F) (p : Fin 3) :
    (physical z H N o δ y p).coeff 11 = R.w y p ∧
    (physical z H N o δ y p).coeff 12 = R.w y p*(g H N o oC δ+a N oC δ p) ∧
    (physical z H N o δ y p).coeff 13 =
      R.w y p*(R.q₂ δ y p+g H N o oC δ*a N oC δ p+(g H N o oC δ)^2/2) ∧
    (physical z H N o δ y p).coeff 14 =
      R.w y p*(R.q₃ δ y p+g H N o oC δ*R.q₂ δ y p+(g H N o oC δ)^2/2*a N oC δ p+
          (g H N o oC δ)^3/6) ∧
    (physical z H N o δ y p).coeff 15 =
      R.w y p*(R.q₄ δ y p+g H N o oC δ*R.q₃ δ y p+(g H N o oC δ)^2/2*R.q₂ δ y p+
        (g H N o oC δ)^3/6*a N oC δ p+(g H N o oC δ)^4/24) := by
  have h12 := actual_original_pair_grades z H (pairLeft N p) (pairRight N p)
    (pairOmit N p) (∑ k,N k) o (R.means p) oC δ y R.row_zero (R.col_zero p) (omittedRead N p)
  have h13 := actual_original_pair_cubic z H (pairLeft N p) (pairRight N p)
    (pairOmit N p) (∑ k,N k) o (R.means p) oC δ y R.row_zero (R.col_zero p) (omittedRead N p)
  have h14 := actual_original_pair_quartic z H (pairLeft N p) (pairRight N p)
    (pairOmit N p) (∑ k,N k) o (R.means p) oC δ y R.row_zero (R.col_zero p) (omittedRead N p)
    R.r R.cardR eps R.epsSign (R.omittedOutside p) (R.c p) R.row_read (R.col_read p)
  refine ⟨h12.1,h12.2.1,?_,?_,?_⟩
  · rw [show (physical z H N o δ y p).coeff 13 = R.w y p *
      (R.b₂ p+(g H N o oC δ+a N oC δ p)^2/2+(h N y p)^2/6) from h12.2.2]
    unfold q₂
    field_simp [show (2 : F) ≠ 0 by decide, show (6 : F) ≠ 0 by decide]
    ring
  · rw [show (physical z H N o δ y p).coeff 14 = R.w y p *
      (R.b₃ p+R.b₂ p*(g H N o oC δ+a N oC δ p)+(g H N o oC δ+a N oC δ p)^3/6+
        (g H N o oC δ+a N oC δ p)*(h N y p)^2/6) from h13]
    unfold q₂ q₃
    field_simp [show (2 : F) ≠ 0 by decide, show (6 : F) ≠ 0 by decide]
    ring
  · rw [show (physical z H N o δ y p).coeff 15 = R.w y p *
      (R.b₄ p+R.b₃ p*(g H N o oC δ+a N oC δ p)+R.b₂ p*((g H N o oC δ+a N oC δ p)^2/2+(h N y p)^2/6)+
        (g H N o oC δ+a N oC δ p)^4/24+(g H N o oC δ+a N oC δ p)^2*(h N y p)^2/12+
            (h N y p)^4/120) from h14]
    exact congrArg (fun q => R.w y p * q)
      (quartic_covariance (g H N o oC δ) (a N oC δ p) (h N y p) (R.b₂ p) (R.b₃ p) (R.b₄ p))

private theorem physical_sum (δ y : F) (d : ℕ) :
    (∑ p, (physical z H N o δ y p).coeff d) = (expPairedMainAfter z H N (o+δ+y) (o+
        δ-y)).coeff d := by
  simp only [Fin.sum_univ_three, physical, pairLeft, pairRight,
    expPairedMainAfter, coeff_add]; rfl

/-- All five true absolute physical zeros yield the literal original weighted
sums without a shared-scale premise or division. The common phase is removed
triangularly: degree k only uses already-proved lower sums. -/
theorem weighted_zeros (δ y : F)
    (zero : ∀ d < 16, (expPairedMainAfter z H N (o+δ+y) (o+δ-y)).coeff d = 0) :
    (∑ p, R.w y p) = 0 ∧
    (∑ p, R.w y p*a N oC δ p) = 0 ∧
    (∑ p, R.w y p*R.q₂ δ y p) = 0 ∧
    (∑ p, R.w y p*R.q₃ δ y p) = 0 ∧
    (∑ p, R.w y p*R.q₄ δ y p) = 0 := by
  have take (d : ℕ) (hd : d < 16) : (∑ p, (physical z H N o δ y p).coeff d) = 0 :=
    (physical_sum (z := z) (H := H) (N := N) (o := o) δ y d).trans (zero d hd)
  have z0 := take 11 (by decide)
  have z1 := take 12 (by decide)
  have z2 := take 13 (by decide)
  have z3 := take 14 (by decide)
  have z4 := take 15 (by decide)
  have g11 (p : Fin 3) := (R.grades δ y p).1
  have g12 (p : Fin 3) := (R.grades δ y p).2.1
  have g13 (p : Fin 3) := (R.grades δ y p).2.2.1
  have g14 (p : Fin 3) := (R.grades δ y p).2.2.2.1
  have g15 (p : Fin 3) := (R.grades δ y p).2.2.2.2
  simp only [g11] at z0
  simp only [g12] at z1
  simp only [g13] at z2
  simp only [g14] at z3
  simp only [g15] at z4
  have h1 : (∑ p, R.w y p*a N oC δ p) = 0 := by
    calc
      _ = (∑ p, R.w y p*(g H N o oC δ+a N oC δ p))-g H N o oC δ*(∑ p, R.w y p) := by
        simp only [Fin.sum_univ_three]; ring
      _ = _ := by rw [z1,z0]; ring
  have h2 : (∑ p, R.w y p*R.q₂ δ y p) = 0 := by
    have h := remove_common_grade_two (g H N o oC δ) (R.w y 0) (R.w y 1) (R.w y 2)
      (a N oC δ 0) (a N oC δ 1) (a N oC δ 2) (R.q₂ δ y 0) (R.q₂ δ y 1) (R.q₂ δ y 2)
      (by simpa only [Fin.sum_univ_three] using z0)
      (by simpa only [Fin.sum_univ_three] using h1)
    rw [Fin.sum_univ_three, ← h]
    simpa only [Fin.sum_univ_three] using z2
  have h3 : (∑ p, R.w y p*R.q₃ δ y p) = 0 :=
    (drop_common_cubic (g H N o oC δ) (R.w y) (a N oC δ)
      (R.q₂ δ y) (R.q₃ δ y) z0 h1 h2).symm.trans z3
  have h4 : (∑ p, R.w y p*R.q₄ δ y p) = 0 :=
    (drop_common_quartic (g H N o oC δ) (R.w y) (a N oC δ) (R.q₂ δ y) (R.q₃ δ y)
      (R.q₄ δ y) z0 h1 h2 h3).symm.trans z4
  exact ⟨z0,h1,h2,h3,h4⟩

end OrderedThreeFrame

end RF.CyclicRootRoles.At22.ZeroRepeat
