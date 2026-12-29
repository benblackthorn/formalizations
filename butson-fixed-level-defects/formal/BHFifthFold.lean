module

public import BHFifthWalk

import BHFifthTrace

/-! Combine the four sections. Two short trajectories also exclude every
positive identity time below forty, distinguishing the exceptional profiles. -/

public section

namespace Butson.Fifth.Orbit

open DirectionLaw DirectionLaw.Optimizer
open DirectionLaw.Exceptional.PowerTrace
local notation "Z" => ZMod 5

noncomputable section

/-- A pair of return maps detects all positive return times below forty steps. -/
@[expose] def Long (a b : Table) : Prop :=
  ∀ k : Fin 8, k.val ≠ 0 → (next a)^[k.val] (0,1) ≠ (0,1) ∨
    (next b)^[k.val] (0,1) ≠ (0,1)

/-- Only seven possible multiples of five need a test. -/
instance testLong (a b : Table) : Decidable (Long a b) := by unfold Long; infer_instance

private theorem no_identity {π : Family 5} {a b : Table} (ha : Valid π 1 a) (hb : Valid π 2 b)
    (long : Long a b) {n : ℕ} (hp : 0 < n) (hs : n < 40) (eq : (turn π)^[n] = id) :
    False := by
  obtain ⟨k,rfl⟩ := return_time (π := π) (h := 1) (x := (0,1)) (y := (0,1))
    (n := n) (by decide) (congrFun eq _)
  have back (h : Z) (s : Table) (v : Valid π h s) : (next s)^[k] (0,1) = (0,1) := by
    have e := iterate v k (0,1)
    rw [eq] at e
    exact congrArg (fun z : Address => (z.1,z.2.2.2)) e.symm
  exact (long ⟨k,by omega⟩ (by simp; omega)).elim (fun e => e (back 1 a ha))
    (fun e => e (back 2 b hb))

private theorem forty {π : Family 5} {a b : Table} (ha : Valid π 1 a) (hb : Valid π 2 b)
    (long : Long a b) : 40 ≤ cyclic π := by
  let f := fun i : Fin 40 => (⟨(turn π)^[i.val], i.val, rfl⟩ : ↥(powers π))
  have notLess (i j : Fin 40) (e : f i = f j) : ¬ i.val < j.val := by
    intro h
    apply no_identity ha hb long (n := j.val-i.val) (by omega) (by omega)
    funext z
    apply ((act_bijective π 1).1.iterate i.val)
    change (turn π)^[i.val] ((turn π)^[j.val-i.val] z) = (turn π)^[i.val] z
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le]
    exact congrFun (congrArg Subtype.val e.symm) z
  have inj : Function.Injective f := by
    intro i j e
    exact Fin.ext (le_antisymm (not_lt.mp (notLess j i e.symm)) (not_lt.mp (notLess i j e)))
  simpa only [Nat.card_fin, cyclic] using Nat.card_le_card_of_injective f inj

private def select (a b c d : Table) (h : NZ) : Table := list5 a a b c d h.val

private theorem components {π : Family 5} {a b c d : Table}
    (ha : Valid π 1 a) (hb : Valid π 2 b) (hc : Valid π 3 c) (hd : Valid π 4 d)
    (h : NZ) : Valid π h.val (select a b c d h) := by
  obtain ⟨i,hi⟩ := h
  have four : ∀ i : Z, i ≠ 0 → i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases four i hi with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private theorem four_sum (f : NZ → ℝ) : (∑ h, f h) =
    f ⟨1,by decide⟩ + f ⟨2,by decide⟩ + f ⟨3,by decide⟩ + f ⟨4,by decide⟩ := by
  rw [show (Finset.univ : Finset NZ) =
      {⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- A representative's two full defects and the lower bound on its cyclic order. -/
@[expose] def Counts (π : Family 5) (r : ℕ) : Prop :=
  Quintic.R π 1 = r ∧ Quintic.S π 1 = 69 ∧ 40 ≤ cyclic π

/-- Certify both separate orbit counts and the cyclic order from four physical tables. -/
theorem certify {π : Family 5} {a b c d : Table}
    (ha : Valid π 1 a) (hb : Valid π 2 b) (hc : Valid π 3 c) (hd : Valid π 4 d)
    (long : Long a b) {r : ℕ} (size : r =
      45 + ((leaders a).card + (leaders b).card + (leaders c).card + (leaders d).card)) :
    Counts π r := by
  have v := components ha hb hc hd
  refine ⟨?_, ?_, forty ha hb long⟩
  · have m := count_sections (I := fun h => ↥(leaders (select a b c d h))) π
      (cycle π) (Set.Subset.refl _) (included π) (fun h => realSection (v h) h.property)
    rw [four_sum] at m
    rw [(traces _ _).1, size]
    push_cast
    simp only [Fintype.card_coe] at m
    exact m
  · have m := count_sections (I := fun _ => Option Z) π (all π)
      (included π) (Set.Subset.refl _) (fun h => jointSection (v h))
    rw [four_sum, show Fintype.card (Option Z) = 6 by decide] at m
    rw [(traces _ _).2]
    exact m.trans (by norm_num)

end

end Butson.Fifth.Orbit
