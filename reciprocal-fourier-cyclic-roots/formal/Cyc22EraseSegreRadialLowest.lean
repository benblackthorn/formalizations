module

public import Cyc22EraseSegreRadialDependence
public import Mathlib.Data.Finset.Max

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.FibreBasis
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {g s : R}

omit [Algebra ℂ R] in
theorem remove_power (reg : RegularAt g) (n : ℕ) (x : R) (h : g^n*x = 0) : x = 0 := by
  induction n with
  | zero => rwa [pow_zero,one_mul] at h
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (reg _ h)

/-- A relation can start above degree zero. Cancel only powers of
    the regular radial element, never a parameter coefficient. -/
theorem least_coefficient (reg : RegularAt g) {m : ℕ} (c : Fin m → Param)
    (dead : (∑ i, ev s (c i) * g^i.val) = 0) (nz : ∃ i, c i ≠ 0) :
    ∃ U : Param, U ≠ 0 ∧ ∃ B : R, ev s U = g*B := by
  let K := Finset.univ.filter (fun i => c i ≠ 0)
  obtain ⟨j,hj⟩ := nz
  have pos : K.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let k := K.min' pos
  have ck : c k ≠ 0 := (Finset.mem_filter.mp (K.min'_mem pos)).2
  have first (i : Fin m) (ci : c i ≠ 0) : k ≤ i :=
    K.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ci⟩)
  let term (i : Fin m) := ev s (c i) * g^(i.val-k.val)
  have shifted : (∑ i, term i) = 0 := by
    apply remove_power reg k.val
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl ?_).trans dead
    intro i _
    unfold term
    by_cases h : c i = 0
    · rw [h,map_zero,zero_mul,mul_zero,zero_mul]
    · have le : k.val ≤ i.val := first i h
      rw [mul_left_comm,← pow_add,Nat.add_sub_of_le le]
  have kill (i : Fin m) (ne : i ≠ k) : specialize g (term i) = 0 := by
    unfold term
    by_cases h : c i = 0
    · rw [h,map_zero,zero_mul,map_zero]
    · have lt : k.val < i.val := show k < i from lt_of_le_of_ne (first i h) ne.symm
      have d : i.val-k.val ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt lt)
      rw [map_mul,map_pow,parameter_zero,zero_pow d,mul_zero]
  have spec : specialize g (ev s (c k)) = 0 := by
    have h := congrArg (specialize g) shifted
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
      (fun i _ ne => kill i ne)] at h
    simpa only [term,Nat.sub_self,pow_zero,mul_one] using h
  exact ⟨c k,ck,multiple_of_zero g _ spec⟩

theorem radial_open {q a : ℂ} (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (ok : Allowed q a) :
    let d := finalPlane q a
    let m := d.moving q
    ∃ U : Param, U ≠ 0 ∧ ∃ B : Track d q, ev m.s U = m.g * B := by
  let d := finalPlane q a
  obtain ⟨_,_,_,q0,cover,_⟩ := lifted hq rad k₀ ok
  obtain ⟨c,dead,nz⟩ := radial_dependence q0 cover (d.moving q).g
  exact least_coefficient (d.family q).saturated_regular c dead nz

end Plane.Interior.Spread.FibreBasis
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
