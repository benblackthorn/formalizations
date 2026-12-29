module

public import RFT41C14BoundaryScale

public section

/- Translation removes only an invertible factor, never the
   character value of an individual original generator. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

/-- Restriction of a function along an affine parametrization. -/
@[expose] def onGrid (e d : K) (f : Slice) : Slice := fun t => f (addr e d t)

theorem moved (hq : IsPrimitiveRoot q 14) (k e d : K) (hd : d ≠ 0) (f : Slice)
    (orig : momentAt q k f = 0) : momentAt q (k*d) (onGrid e d f) = 0 := by
  have eq : ψ q (k*e) * momentAt q (k*d) (onGrid e d f) = momentAt q k f := by
    rw [momentAt,Finset.mul_sum,momentAt]
    apply Fintype.sum_equiv (shift e d hd)
    intro t
    change ψ q (k*e) * (ψ q (k*d*t)*f (addr e d t)) =
      ψ q (k*(e+d*t))*f (addr e d t)
    rw [mul_add k e,mul_assoc k d t,ψ_add hq,mul_assoc]
  exact (mul_eq_zero.mp (eq.trans orig)).resolve_left (ψ_ne hq _)

variable {M N Y Z : Layer} {w v l s : Slice}

variable {e d y z : K}

theorem Wire.moved_row (h : Wire q M N Y Z w v l s) (hq : IsPrimitiveRoot q 14)
    (sc : Scale Y Z e d y z) (i : K) (hit : i ∈ N) :
    momentAt q (i*d) (onGrid e d (l-s)) = 0 := by
  apply moved hq _ _ _ sc.nz
  rw [← (h.slim i).mp hit,momentAt,image_eq hq]
  exact Finset.sum_congr rfl fun t _ => by rw [mul_comm i t]

theorem Wire.moved_col (h : Wire q M N Y Z w v l s) (hq : IsPrimitiveRoot q 14)
    (sc : Scale Y Z e d y z) (r : K) (out : r ∉ M) :
    momentAt q (-(r*d)) (onGrid e d (image q w)) = 0 := by
  have z : w r = 0 := Classical.byContradiction fun nz => out ((h.long r).mp nz)
  rw [← neg_mul]
  apply moved hq _ _ _ sc.nz
  rw [momentAt,inverse hq,z,mul_zero]

theorem Wire.moved_signs (h : Wire q M N Y Z w v l s) (sc : Scale Y Z e d y z) :
    (∀ t, t ≠ 0 → onGrid e d (l-s) t = (stripe {y,z} t:ℂ) * onGrid e d (l+s) t) ∧
    (∀ t, t ≠ 1 → -onGrid e d (image q w) t =
      (stripe {y,z} t:ℂ) * onGrid e d (image q v) t) := by
  constructor
  · intro t t0
    unfold onGrid
    by_cases t1 : t = 1
    · subst t
      obtain ⟨a,b⟩ := h.missing _ sc.stop.1 sc.stop.2
      simp [a,b]
    obtain ⟨key,unique⟩ := sc.rest t t0 t1
    rw [← sc.bits t t0]
    exact (h.alone _ key unique).2.2.1
  · intro t t1
    unfold onGrid
    by_cases t0 : t = 0
    · subst t
      have z := h.both _ sc.start.1 sc.start.2
      have a := (h.plus _).mp sc.start.1
      rw [z,add_zero] at a
      rw [z,a,neg_zero,mul_zero]
    obtain ⟨key,unique⟩ := sc.rest t t0 t1
    rw [← sc.bits t t0]
    have e := (h.alone _ key unique).2.2.2
    rw [← zero_sub]
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e)).symm

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
