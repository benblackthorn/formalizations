module

public import ConductorDescent.Interval.SevenSites.Lift
import Mathlib.Data.ZMod.Basic

/-!
# The pivot of a primitive pair has absolute value one
-/

public section

namespace ConductorDescent.Interval.SevenSites

variable {a b : Line.Triple}

private theorem reference (h : Restricted a b)
    (prim : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ a i) → (∀ i, (d : ℤ) ∣ b i) → d = 1) :
    ∃ t, Used a b t ∧ residue t ≠ 0 ∧ Level a residue (residue t) ∧
      (Level b residue (residue t) ∨ Level b residue (-residue t)) := by
  obtain ⟨eq,r,ha,hb⟩ := reduce_pair h
  have some : ∃ i, residue (a i) ≠ 0 := by
    by_contra! all
    have empty : count b residue = 0 := by rw [← eq]; simp [count,all]
    have right (i) : residue (b i) = 0 := by
      by_contra bad
      have one := Finset.single_le_sum
        (f := fun j => if residue (b j) = 0 then 0 else 1)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      unfold count at empty
      rw [empty] at one
      simp [bad] at one
    have := prim 5 (fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (all i))
      (fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (right i))
    contradiction
  obtain ⟨i, hi⟩ := some
  have e := (ha i).resolve_left hi
  exact ⟨a i,left_used a b i,hi,e.symm ▸ ha,e.symm ▸ hb⟩

theorem pivot (h : Restricted a b)
    (prim : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ a i) → (∀ i, (d : ℤ) ∣ b i) → d = 1) :
    ∃ t, Used a b t ∧ residue t ≠ 0 ∧ (t = 1 ∨ t = -1) ∧ Level a residue (residue t) ∧
      (Level b residue (residue t) ∨ Level b residue (-residue t)) := by
  obtain ⟨t, ht, hn, ha, hb⟩ := reference h prim
  have dv {x} (hx : Used a b x) : (t.natAbs : ℤ) ∣ x := by
    rw [Int.natCast_natAbs, abs_dvd]
    exact ⟨_, recover h ht hn hx⟩
  have unit := prim t.natAbs (fun i => dv (left_used _ _ i)) (fun i => dv (right_used _ _ i))
  exact ⟨t, ht, hn, by omega, ha, hb⟩

end ConductorDescent.Interval.SevenSites
