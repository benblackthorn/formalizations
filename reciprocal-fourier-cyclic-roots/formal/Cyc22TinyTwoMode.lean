module

public import Cyc22TinyTwoProfile

public section

noncomputable section
namespace Cyc22Tiny11.TwoHits
open scoped BigOperators Classical

variable {L K : Type} [Field L] [Field K] {w : L} {p : F → Bool}
  {a b c : F} {C : Fin 3 → L} {H : F → Prop}

theorem read_roll (P : Place K) (v : F → K) (t m : F) (hm : m ≠ 0) :
    transform P.z (roll p v t) m =
      value (Orbit.mode P m hm).z p t * transform P.z v m := by
  change (∑ h : F, entry P.z m h * (∑ j : F, if p j then v (h+t*j) else 0)) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold value
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases u : p j with
  | false => simp
  | true =>
    have hit := Orbit.translated P m (t*j) v
    simpa [Orbit.mode,Orbit.product P] using hit

private theorem live_mode (P : Place K) (v : F → K) (nv : v ≠ 0)
    (z : (∑ h, v h) = 0) : ∃ m : F, m ≠ 0 ∧ transform P.z v m ≠ 0 := by
  by_contra dead
  have e : transform P.z v = 0 := by
    funext m
    by_cases hm : m = 0
    · subst m
      change transform P.z v 0 = 0
      simp only [transform,entry,zero_mul,P.zero,one_mul,z]
    change transform P.z v m = 0
    by_contra nonzero
    exact dead ⟨m,hm,nonzero⟩
  apply nv
  funext t
  change v t = 0
  rw [← P.inverse v t,e,transform_zero]

/-- The binary root is shared by all the holes. The scalar transfer is
    relation-preserving on the three-by-eleven bank, not a map L → K. -/
theorem common_test (P : Place K) (e : ℤ →+* L) (inj : Function.Injective e)
    (r : ℤ →+* K) (eq : Equations w p a b c C H) :
    ∃ Q : Place K, ∀ l, H l → value Q.z p (b-l) = value Q.z p (c-l) := by
  have nx : shifted w C ≠ 0 := by
    intro gone
    have x : power w 0 * C 0 = 0 := congrFun gone (0,0)
    rw [power,show (0 : F).val = 0 by decide,pow_zero,one_mul] at x
    exact eq.solo x
  obtain ⟨T⟩ := Integral.extract e inj r P.two (shifted w C) nx
  obtain ⟨v,nv,z,roll_eq⟩ := common_profile P eq T
  obtain ⟨m,hm,nz⟩ := live_mode P v nv z
  refine ⟨Orbit.mode P m hm,?_⟩
  intro l hl
  apply mul_right_cancel₀ nz
  rw [← read_roll P v (b-l) m hm,← read_roll P v (c-l) m hm,roll_eq l hl]

end Cyc22Tiny11.TwoHits
end
