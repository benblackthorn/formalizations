module

public import ConductorDescent.Interval.TriangleShortage
import ConductorDescent.Boundary.Slices

/-!
# A common slice at primes of size at least eleven

For a list of at most eighteen letters, either some slice is empty or
there is a singleton slice. Omission of its letter in the latter case would use
eight distinct letters in one slice and one in each remaining slice.
The resulting eighteen-letter list would have no repetition.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {r m : ℕ} {X : Multiset ℂ}

theorem separate (rp : r.Prime) (pos : 0 < m) (cop : r.Coprime m)
    (Y : Fin r → Multiset ℂ) (letters : ∀ i, AllLetters m (Y i))
    (nd : ∀ i, (Y i).Nodup) :
    (∑ i, (Y i).map (fun z => (root (r * m) ^ m) ^ i.val * z)).Nodup := by
  let w := root (r * m) ^ m
  have prim : IsPrimitiveRoot w r :=
    (root_primitive (r * m) (Nat.mul_pos rp.pos pos).ne').pow
      (Nat.mul_pos rp.pos pos) (Nat.mul_comm r m)
  have nz := prim.ne_zero rp.pos.ne'
  have power := prim.pow_of_coprime m cop.symm
  let B := fun i : Fin r => (Y i).map (fun z => w ^ i.val * z)
  have signature (z : ℂ) (i : Fin r) (hit : z ∈ B i) : z ^ m = (w ^ m) ^ i.val := by
    obtain ⟨v, mem, rfl⟩ := Multiset.mem_map.mp hit
    rw [mul_pow, letters i v mem, mul_one, pow_right_comm]
  change (∑ i, B i).Nodup
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [Multiset.count_sum']
  by_cases hit : ∃ i, z ∈ B i
  · obtain ⟨i, hi⟩ := hit
    rw [Finset.sum_eq_single_of_mem i (mem_univ _)]
    · have each : (B i).Nodup := (nd i).map (mul_right_injective₀ (pow_ne_zero _ nz))
      exact Multiset.nodup_iff_count_le_one.mp each z
    · intro j _ ne
      exact Multiset.count_eq_zero.mpr (fun hj => ne (Fin.ext
        (power.pow_inj j.isLt i.isLt ((signature z j hj).symm.trans (signature z i hi)))))
  · rw [sum_eq_zero fun i _ => Multiset.count_eq_zero.mpr (fun h => hit ⟨i, h⟩)]
    exact Nat.zero_le _

theorem common_large (ko : Odd m) (dv : 3 ∣ m) (rp : r.Prime) (large : 11 ≤ r)
    (cop : r.Coprime m) (Y : Fin r → Multiset ℂ) (letters : ∀ i, AllLetters m (Y i))
    (same : ∀ i j, (Y i).sum = (Y j).sum)
    (parts : X = ∑ i, (Y i).map (fun z => (root (r * m) ^ m) ^ i.val * z))
    (small : X.card ≤ 18) (repeats : X.card = 18 → ¬ X.Nodup) :
    ∃ u, ∀ i, Y u ≤ Y i := by
  by_cases empty : ∃ i, Y i = 0
  · obtain ⟨u, hu⟩ := empty
    exact ⟨u, fun _ => by simp [hu]⟩
  have pos (i) : 1 ≤ (Y i).card := Multiset.card_pos.mpr (fun h => empty ⟨i, h⟩)
  let cost := fun i => (Y i).card - 1
  have amount (i) : (Y i).card = 1 + cost i := by dsimp only [cost]; have := pos i; omega
  have mass : X.card = r + ∑ i, cost i := by
    rw [weight_of_slices _ _ parts]
    simp only [amount, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have limit (i) : cost i ≤ ∑ j, cost j :=
    single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have some : ∃ u, (Y u).card = 1 := by
    by_contra! no
    have ge (i) : 1 ≤ cost i := by have := no i; have := amount i; omega
    have le : r ≤ ∑ i, cost i := by
      simpa using sum_le_sum (s := univ) (fun i _ => ge i)
    omega
  obtain ⟨u, hu⟩ := some
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hu
  have legal : a ∈ roots m := letters u a (by simp [ha])
  refine ⟨u, fun i => ?_⟩
  rw [ha, Multiset.singleton_le]
  by_contra miss
  have len : (Y i).card ≤ 8 := by have := limit i; have := amount i; omega
  have eq : (Y i).sum = a := by rw [same i u, ha, Multiset.sum_singleton]
  obtain ⟨eight, clean⟩ := missing ko dv legal (letters i) len eq miss
  have spent : cost i = 7 := by rw [amount] at eight; omega
  apply repeats (by have := limit i; omega)
  rw [parts]
  apply separate rp ko.pos cop Y letters
  intro j
  by_cases ji : j = i
  · exact ji ▸ clean
  have le := single_le_sum (f := cost) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ji, mem_univ j⟩)
  rw [← sum_erase_add _ _ (mem_univ i)] at mass
  have one : (Y j).card = 1 := by rw [amount]; omega
  obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp one
  rw [hw]
  exact Multiset.nodup_singleton w

end ConductorDescent.Interval.Triangles
