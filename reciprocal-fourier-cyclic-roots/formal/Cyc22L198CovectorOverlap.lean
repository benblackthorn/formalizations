module

public import Cyc22L198CovectorPoint

public section

namespace RF.CyclicRootRoles.At22.Overlap
open scoped BigOperators Classical
noncomputable section
variable {h : Weight} {i : G} {m n : Mark}
variable {T : Type} [CommRing T]
variable {z : Pair} {d : ℂ}

/- At the algebra level the reverse factor is the old value of the
   new gauge coordinate. This includes nilpotent test algebras. -/

theorem one_across (src : atBoundary h i m z) (one : localUnitLength h i m z)
    (hd : d*z.2 n = 1) : localUnitLength h i n (repaint z d) := by
  have ok := vanishes (forward src hd)
  let F := incMap ok
  let τ := back (factorAt ok)
  have test : τ.comp F = ev (repaint z d) := back_into ok
  have previous : ev (repaint z d) (reciprocal m) = d := by
    rw [rec_value]
    change d * z.2 m = d
    rw [src.2.1, mul_one]
  have prevUnit : IsUnit (ev (repaint z d) (reciprocal m)) := by
    rw [previous]
    exact unit_of_inverse ((mul_comm (z.2 n) d).trans hd)
  obtain ⟨b,hb⟩ := inverse_of_unit (unit_into ok prevUnit)
  have chart : special h i m ≤ RingHom.ker (scale F b) :=
    move_special (included ok) hb
  have recoverPoint : τ.comp (scale F b) = ev z := by
    have a : τ (F (reciprocal m)) = d :=
      (DFunLike.congr_fun test _).trans previous
    have inv : τ b * d = 1 := by
      have e : τ (b * F (reciprocal m)) = τ 1 := congrArg τ hb
      rwa [map_mul, a, map_one] at e
    rw [post]
    exact (congrArg (fun G => scale G (τ b)) (test.trans (paint z d))).trans
      (twice _ _ _ inv)
  have good (u : Ambient) (hu : ev z u ≠ 0) : IsUnit (scale F b u) := by
    have eq : τ (scale F b u) = ev z u := DFunLike.congr_fun recoverPoint u
    apply reflects (factorAt ok)
    change IsUnit (τ (scale F b u))
    rw [eq]
    exact unit_of_inverse (inv_mul_cancel₀ hu)
  let c := F.comp MvPolynomial.C
  have scalar : scale F b = c.comp (ev z) := by
    apply DFunLike.ext
    intro u
    have same := old_scalar src one chart good u
    rw [scale_C] at same
    exact same
  have ub : b = c (z.2 n) := by
    have e : scale F b (reciprocal n) = c (ev z (reciprocal n)) :=
      DFunLike.congr_fun scalar _
    have key : F (reciprocal n) = 1 := gauge_one (included ok)
    rwa [scale_c, key, mul_one, rec_value] at e
  have ud : F (reciprocal m) = c d := by
    refine inverse_unique ((mul_comm _ _).trans hb) ?_
    rw [ub, ← map_mul, hd, map_one]
  have identity : F = c.comp (ev (repaint z d)) := by
    calc
      F = scale (scale F b) (F (reciprocal m)) :=
        (twice F b _ ((mul_comm _ _).trans hb)).symm
      _ = c.comp (ev (repaint z d)) := by
        rw [scalar, ud]
        exact ((congrArg (fun G => c.comp G) (paint z d)).trans (post _ _ _)).symm
  apply recover ok
  intro u
  exact DFunLike.congr_fun identity u

theorem return_norm (hm : z.2 m = 1) (hd : d*z.2 n = 1) :
    z.2 n * (repaint z d).2 m = 1 := by
  change z.2 n * (d * z.2 m) = 1
  rw [hm, mul_one, mul_comm, hd]

theorem length_iff (src : atBoundary h i m z) (hd : d*z.2 n = 1) :
    localUnitLength h i m z ↔ localUnitLength h i n (repaint z d) := by
  refine ⟨fun one => one_across src one hd, ?_⟩
  intro two
  have b := one_across (forward src hd) two (return_norm src.2.1 hd)
  rwa [reset hd] at b

end
end RF.CyclicRootRoles.At22.Overlap
