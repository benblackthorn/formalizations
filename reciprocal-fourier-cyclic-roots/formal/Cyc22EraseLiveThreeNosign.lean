module

public import Cyc22EraseLiveThreeSame

public section

/- If both cubic coefficients survive then a nonsquare ratio in e₂
   is impossible. Otherwise keep the homogeneous tenth-digit test. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
open Moment
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {M : Finset Axis} {t s : Triad}

theorem reverse_test (m : uv M * p t + vu M * p s = 0) :
    p s * vu M = p t * (-uv M) := by
  calc
    _ = uv M * p t + vu M * p s - uv M * p t := by ring
    _ = _ := by rw [m]; ring

theorem ratio (st : Separate t) (ss : Separate s)
    (nv : vu M ≠ 0) (law : uv M*p t + vu M*p s=0)
    (e3law : ef M*r t + fe M*r s=0) (ne : ef M ≠ 0) (nf : fe M ≠ 0) :
    -(uv M * vu M) ∈ Half.squares := by
  have eq : r t ≠ 0 ↔ r s ≠ 0 := by
    constructor
    · intro z h
      rw [h,mul_zero,add_zero] at e3law
      exact mul_ne_zero ne z e3law
    intro z h
    rw [h,mul_zero,zero_add] at e3law
    exact mul_ne_zero nf z e3law
  have pt : p t ≠ 0 := normalized_e2 (keep_separate st _) (centered _)
  have ps : p s ≠ 0 := normalized_e2 (keep_separate ss _) (centered _)
  have eq' : p t ∈ Half.squares ↔ p s ∈ Half.squares :=
    (square_class (keep_separate st _) (centered t)).trans
      (eq.trans (square_class (keep_separate ss _) (centered s)).symm)
  have product : ∀ a b : Axis, a ≠ 0 → b ≠ 0 →
      (a ∈ Half.squares ↔ b ∈ Half.squares) → a*b ∈ Half.squares := by decide
  have divide : ∀ a b : Axis, a*b ∈ Half.squares → b ∈ Half.squares → a ∈ Half.squares :=
    by decide
  have square : ∀ a : Axis, a ≠ 0 → a^2 ∈ Half.squares := by decide
  refine divide _ _ ?_ (product _ _ pt ps eq')
  rw [show -(uv M*vu M)*(p t*p s) = (vu M*p s)^2 by
    calc
      _ = (p t * (-uv M))*vu M*p s := by ring
      _ = _ := by rw [← reverse_test law]; ring]
  exact square _ (mul_ne_zero nv ps)

theorem quartic (pt : p t ≠ 0) (law : uv M*p t + vu M*p s=0)
    (q : quad M (p t) (p s)=0) : quad M (vu M) (-uv M) = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero 2 pt)
  have e (a b : Axis) :
      (2*(a*vu M+b*(-uv M))^2+(a*vu M)*(b*(-uv M))) * p t^2 =
      (2*(a*p t+b*p s)^2+(a*p t)*(b*p s)) * vu M^2 := by
    calc
      _ = 2*(a*(p t*vu M)+b*(p t*(-uv M)))^2+
        (a*(p t*vu M))*(b*(p t*(-uv M))) := by ring
      _ = _ := by rw [← reverse_test law]; ring
  calc
    _ = quad M (p t) (p s)*vu M^2 := by
      unfold quad
      rw [← right_bill,← right_bill]
      simp only [e]
    _ = 0 := by rw [q,zero_mul]

/-- Alternatives on the two quadratic and two cubic sums and the quartic test. -/
@[expose] def Out (M : Finset Axis) : Prop :=
  uv M = 0 ∨ vu M = 0 ∨
  (uv M + vu M = 0 ∧ ef M ≠ fe M) ∨
  (-(uv M * vu M) ∉ Half.squares ∧ ef M ≠ 0 ∧ fe M ≠ 0) ∨
  quad M (vu M) (-uv M) ≠ 0

theorem nonzero_drift (st : Separate t) (ss : Separate s)
    (over : (Triple.triple t ∩ Triple.triple s).card ≤ 1)
    (h : Checked M t s) (nz : drift M ≠ 0) (out : Out M) : False := by
  have e := h.seventh.resolve_left nz
  obtain ⟨law,e3law,q⟩ := common_tests h e
  have neq : uv M ≠ vu M := by
    intro eq
    exact nz ((drift_diff h.sixth).symm.trans (sub_eq_zero.mpr eq))
  have pt : p t ≠ 0 := normalized_e2 (keep_separate st _) (centered _)
  have ps : p s ≠ 0 := normalized_e2 (keep_separate ss _) (centered _)
  have nu : uv M ≠ 0 := by
    intro z
    rw [z,zero_mul,zero_add] at law
    exact neq (z.trans ((mul_eq_zero.mp law).resolve_right ps).symm)
  have nv : vu M ≠ 0 := by
    intro z
    rw [z,zero_mul,add_zero] at law
    exact neq (((mul_eq_zero.mp law).resolve_right pt).trans z.symm)
  rcases out with a|a|a|a|a
  · exact nu a
  · exact nv a
  · refine same_conflict st ss over e (sub_eq_zero.mp ?_) e3law a.2
    apply mul_left_cancel₀ nu
    calc
      _ = uv M*p t + vu M*p s - (uv M+vu M)*p s := by ring
      _ = _ := by rw [law,a.1]; ring
  · exact a.1 (ratio st ss nv law e3law a.2.1 a.2.2)
  exact a (quartic pt law q)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
