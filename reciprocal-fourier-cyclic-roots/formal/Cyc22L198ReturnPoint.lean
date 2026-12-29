module

public import Cyc22L198CutSlots

public section

namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Cyc22.LengthInterface (Lines Live roster)
open Cyc22.LengthInterface.Erasure.Moving.Patch
  (Choice coord varAt intoAfter radial)
open RF.CyclicRootRoles.At22.FixChart
  (Old old_surj old_zero oldImage residue stretch shrink left speed alpha beta
   map_radial map_time map_first)
open RF.CyclicRootRoles.At22.Overlap (ev rec_value)
noncomputable section
variable {H : Weight} {i l : G} {m : Mark} {z : Pair}
variable {k : ↥(roster zeta)} {h w : Vec}
variable (c : Choice zeta k h w)

/- A point of the more thoroughly contracted chart gives a point of
   the original special chart. No converse on arbitrary points here. -/
theorem back_point (point : atBoundary (speed c) c.L (.inl c.I) z) :
    ∃ p : Old c →ₐ[ℂ] ℂ, ∀ u : Ambient, p (oldImage c u) = ev z u := by
  let lift : Old c → Ambient := fun x => Classical.choose (old_surj c x)
  have sectionEq (x : Old c) : oldImage c (lift x) = x :=
    Classical.choose_spec (old_surj c x)
  let value : Old c → ℂ := fun x => ev z (lift x)
  have act (u : Ambient) : value (oldImage c u) = ev z u := by
    have killed : oldImage c (lift (oldImage c u) - u) = 0 := by
      rw [map_sub,sectionEq,sub_self]
    have t : ev z (lift (oldImage c u) - u) = 0 :=
      point.2.2 _ (old_zero c _ killed)
    rw [map_sub] at t
    exact sub_eq_zero.mp t
  have add (x y : Old c) : value (x+y) = value x + value y := by
    obtain ⟨u,rfl⟩ := old_surj c x
    obtain ⟨v,rfl⟩ := old_surj c y
    rw [← map_add, act, act, act, map_add]
  have mul (x y : Old c) : value (x*y) = value x * value y := by
    obtain ⟨u,rfl⟩ := old_surj c x
    obtain ⟨v,rfl⟩ := old_surj c y
    rw [← map_mul, act, act, act, map_mul]
  have zero : value 0 = 0 := by
    have t := act 0
    rwa [map_zero, map_zero] at t
  have one : value 1 = 1 := by
    have t := act 1
    rwa [map_one, map_one] at t
  have scalar (a : ℂ) : value (algebraMap ℂ (Old c) a) = algebraMap ℂ ℂ a := by
    rw [← (oldImage c).commutes a, act]
    change MvPolynomial.eval (evaluateAt z) (MvPolynomial.C a) = a
    rw [MvPolynomial.eval_C]
  let p : Old c →ₐ[ℂ] ℂ :=
    { toFun := value
      map_one' := one
      map_mul' := mul
      map_zero' := zero
      map_add' := add
      commutes' := scalar }
  exact ⟨p, act⟩

theorem backward_slot {p : Old c →ₐ[ℂ] ℂ}
    (act : ∀ u : Ambient, p (oldImage c u) = ev z u) (x : FixChart.LocalVar) :
    p (residue c (coord c x)) = ev z (stretch c (varAt x)) := by
  have t := act (stretch c (varAt x))
  change p (residue c (intoAfter c (shrink c (stretch c (varAt x))))) = _ at t
  rw [left] at t
  exact t

theorem backward_radial {p : Old c →ₐ[ℂ] ℂ}
    (act : ∀ u : Ambient, p (oldImage c u) = ev z u) :
    p (residue c (radial c)) = 0 := by
  have hz : ev z gVar = 0 := by
    rw [ev, gVar, MvPolynomial.eval_X]; rfl
  have t := backward_slot c act .radial
  rw [map_radial, map_mul, hz, mul_zero] at t
  exact t

end
end RF.CyclicRootRoles.At22.Literal
