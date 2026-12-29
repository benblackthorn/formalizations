module

public import Cyc22EraseLiveThreeDyadic

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
open Moment Lifts

/-- Weighted sum of the quadratic masses of the left triples. -/
@[expose] def uv (M : Finset Axis) := bill M (fun x y => mass2 (L x y))
/-- Weighted sum of the quadratic masses of the reflected triples. -/
@[expose] def vu (M : Finset Axis) := bill M (fun x y => mass2 (H x y))
/-- Weighted sum of the cubic masses of the left triples. -/
@[expose] def ef (M : Finset Axis) := bill M (fun x y => mass3 (L x y))
/-- Weighted sum of the cubic masses of the reflected triples. -/
@[expose] def fe (M : Finset Axis) := bill M (fun x y => mass3 (H x y))

theorem plus_bill (M : Finset Axis) (f g : Axis → Axis → Axis) :
    bill M (fun x y => f x y+g x y) = bill M f+bill M g := by
  simp only [bill,mul_add,Finset.sum_add_distrib]

theorem minus_bill (M : Finset Axis) (f g : Axis → Axis → Axis) :
    bill M (fun x y => f x y-g x y) = bill M f-bill M g := by
  simp only [bill,mul_sub,Finset.sum_sub_distrib]

theorem right_bill (M : Finset Axis) (f : Axis → Axis → Axis) (a : Axis) :
    bill M (fun x y => f x y*a) = bill M f*a := by
  simp only [bill,← mul_assoc,Finset.sum_mul]

theorem flat_bill {M : Finset Axis} (h : leading M=0) (a : Axis) :
    bill M (fun _ _ => a) = 0 := by
  have e := right_bill M (fun _ _ => 1) a
  change _ = leading M*a at e
  rw [h,zero_mul] at e
  simpa only [one_mul] using e

theorem drift_diff {M : Finset Axis} (h : leading M=0) : uv M - vu M = drift M := by
  unfold uv vu drift
  rw [← minus_bill]
  have e : (fun x y => mass2 (L x y) - mass2 (H x y)) =
      (fun x y : Axis => (x+y)-1) := by
    funext x y
    simp only [L,H,mass2]
    ring
  rw [e,minus_bill,flat_bill h,sub_zero]

/-- Second elementary symmetric function of the centered triad. -/
@[expose] def p (t : Triad) := e2 (core t)
/-- Third elementary symmetric function of the centered triad. -/
@[expose] def r (t : Triad) := e3 (core t)
/-- Mixed quartic sum at two scalar parameters. -/
@[expose] def quad (M : Finset Axis) (i j : Axis) := bill M (fun x y =>
  2*(mass2 (L x y)*i+mass2 (H x y)*j)^2 + (mass2 (L x y)*i)*(mass2 (H x y)*j))

theorem second_bill (M : Finset Axis) (t s : Triad) :
    bill M (fun x y => d2 (L x y) (H x y) t s) = uv M * p t + vu M * p s :=
  distribute M _ _ (fun x y => mass2 (L x y)) (fun x y => mass2 (H x y))

theorem third_bill (M : Finset Axis) (t s : Triad) :
    bill M (fun x y => d3 (L x y) (H x y) t s) = ef M * r t + fe M * r s :=
  distribute M _ _ (fun x y => mass3 (L x y)) (fun x y => mass3 (H x y))

theorem first_signal (x y : Axis) (t s : Triad) :
    d1 (L x y) (H x y) t s = (x+y)*(mean t-mean s) + 2*mean s := by
  unfold d1
  simp only [L,H,mass]
  ring

variable {M : Finset Axis} {t s : Triad}

theorem common_tests (h : Checked M t s) (mass_eq : mass t=mass s) :
    uv M*p t + vu M*p s = 0 ∧ ef M*r t + fe M*r s = 0 ∧ quad M (p t) (p s)=0 := by
  have e (x y : Axis) : d1 (L x y) (H x y) t s = 2*mean s := by
    rw [first_signal,show mean t=mean s by unfold mean; rw [mass_eq]]
    ring
  have a := h.eighth
  have b := h.ninth
  have d := h.tenth
  simp only [probe8,e,minus_bill,flat_bill h.sixth,sub_zero] at a
  have c : bill M (fun x y => d3 (L x y) (H x y) t s) = 0 := by
    have f (x y : Axis) : probe9 (L x y) (H x y) t s =
        d3 (L x y) (H x y) t s - d2 (L x y) (H x y) t s * (10*(2*mean s)) +
        20*(2*mean s)^3 := by rw [probe9,e]; ring
    simpa only [f,plus_bill,minus_bill,right_bill,flat_bill h.sixth,a,zero_mul,
      sub_zero,add_zero] using b
  refine ⟨(second_bill M t s).symm.trans a,(third_bill M t s).symm.trans c,?_⟩
  have z (x y : Axis) : probe10 (L x y) (H x y) t s =
      d4 (L x y) (H x y) t s + d3 (L x y) (H x y) t s * (6*(2*mean s)) -
      d2 (L x y) (H x y) t s * (30*(2*mean s)^2) + 30*(2*mean s)^4 := by
    rw [probe10,e]
    ring
  change bill M (fun x y => d4 (L x y) (H x y) t s) = 0
  simpa only [z,plus_bill,minus_bill,right_bill,flat_bill h.sixth,a,c,zero_mul,
    sub_zero,add_zero] using d

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
