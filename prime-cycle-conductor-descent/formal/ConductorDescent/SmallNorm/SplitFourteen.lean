module

public import ConductorDescent.Boundary.Shortage
import ConductorDescent.Interval.SevenBase
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Boundary.Slices

/-!
# The first equality case for splitting

At length fourteen the only new possibility over the 105th roots
is one missing singleton replaced by eight distinct letters. The
remaining six slices must be singletons. This excludes the obstruction
for lists with a repeated letter, including the corrected lists at six.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Interval.Triangles Finset

variable {k : ℕ} {X : Multiset ℂ}

private theorem common_at_fourteen (Y : Fin 7 → Multiset ℂ)
    (letters : ∀ i, AllLetters 15 (Y i)) (same : ∀ i j, (Y i).sum = (Y j).sum)
    (parts : X = ∑ i, (Y i).map (fun z => (root (7 * 15) ^ 15) ^ i.val * z))
    (small : X.card ≤ 14) (repeated : X.card = 14 → ¬ X.Nodup) :
    ∃ u, ∀ i, Y u ≤ Y i := by
  obtain ⟨u, _, min⟩ := exists_min_image univ (fun i => (Y i).card) univ_nonempty
  let f := fun i => (Y i).card
  have mass : (∑ i, f i) = X.card := (weight_of_slices _ _ parts).symm
  have short (i) : f u ≤ f i := min i (mem_univ _)
  have low (i) : 6 * f u ≤ ∑ j ∈ univ.erase i, f j := by
    simpa [card_erase_of_mem (mem_univ i)] using
      sum_le_sum (s := univ.erase i) (fun j _ => short j)
  refine ⟨u, fun i => ?_⟩
  rw [← sum_erase_add _ _ (mem_univ i)] at mass
  have lim : 6 * f u + f i ≤ X.card := (Nat.add_le_add_right (low i) _).trans_eq mass
  by_cases empty : f u = 0
  · rw [Multiset.card_eq_zero.mp empty]
    exact zero_le
  by_cases two : 2 ≤ f u
  · have si := short i
    apply contain_if_small (by decide : 0 < 15) (least_three (by decide : Odd 15) (by decide))
      (by decide) _ _ (letters u) (letters i) (by change f u < _; omega) (same u i)
    intro q next
    obtain ⟨j, hj⟩ := (by decide : Odd 15).of_dvd_nat next.dvd
    have := next.lt
    change f i < (3 - f u) * (q - 1)
    rw [show f u = 2 by omega, show 3 - 2 = 1 by decide, one_mul]
    omega
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (show f u = 1 by omega)
  rw [ha, Multiset.singleton_le]
  by_contra miss
  have legal := letters u a (by simp [ha])
  have eq : (Y i).sum = a := by rw [same i u, ha, Multiset.sum_singleton]
  obtain ⟨eight, nd⟩ := missing (by decide : Odd 15) (by decide) legal (letters i)
    (by change f i ≤ _; omega) eq miss
  change f i = 8 at eight
  apply repeated (by omega)
  rw [parts]
  apply separate (by decide : Nat.Prime 7) (by decide : 0 < 15) (by decide) Y letters
  intro j
  by_cases ji : j = i
  · exact ji ▸ nd
  have full : (∑ _j ∈ univ.erase i, f u) = ∑ j ∈ univ.erase i, f j := by
    simp only [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  have one : f u = f j := (sum_eq_sum_iff_of_le (fun l _ => short l)).mp full j
    (mem_erase.mpr ⟨ji, mem_univ j⟩)
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp (show f j = 1 by omega)
  rw [hz]
  exact Multiset.nodup_singleton z

/-- The repeated-letter bound at the first three odd primes. -/
theorem split_fourteen (ho : Odd k) (dv : 3 ∣ k) (letters : AllLetters k X)
    (zero : X.sum = 0) (small : X.card ≤ 14) (repeats : X.card = 14 → ¬ X.Nodup) :
    Cycles k X := by
  induction k using Nat.strong_induction_on generalizing X with
  | ind k lower =>
    rcases split_factor ho dv with ⟨q, only⟩ | rfl | ⟨r, m, rp, rfl, md, choice⟩
    · exact Interval.cycles_of_two_primes ho.pos only letters zero
    · have seven := (by decide : Nat.Prime 7)
      have pos := (by decide : 0 < 15)
      obtain ⟨Y, parts, rows, same⟩ := split_coprime seven pos (by decide) letters zero
      obtain ⟨u, common⟩ := common_at_fourteen Y rows same parts small repeats
      rw [parts]
      exact Interval.assemble_slices seven pos Y rows same u common fun i _ le =>
        fifteen_split (fun z hz => rows i z (Multiset.mem_of_le le hz))
    have mo := ho.of_dvd_nat (Nat.dvd_mul_left m r)
    have lt : m < r * m := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right rp.one_lt mo.pos
    have recurse (Y : Fin r → Multiset ℂ) (f : Fin r → ℂ) (nz : ∀ i, f i ≠ 0)
        (parts : X = ∑ i, (Y i).map (fun z => f i * z)) (rows : ∀ i, AllLetters m (Y i))
        (i) (Z : Multiset ℂ) (le : Z ≤ Y i) (van : Z.sum = 0) : Cycles m Z := by
      have sub : Z.map (fun z => f i * z) ≤ X := by
        rw [parts]
        exact (Multiset.map_le_map le).trans
          (single_le_sum (f := fun j => (Y j).map (fun z => f j * z))
            (fun _ _ => zero_le) (mem_univ i))
      have size := (Multiset.card_le_card sub).trans small
      rw [Multiset.card_map] at size
      refine lower m lt mo md (fun z hz => rows i z (Multiset.mem_of_le le hz)) van size ?_
      intro full nd
      have eq := Multiset.eq_of_le_of_card_le sub (by rw [Multiset.card_map, full]; exact small)
      have all := congrArg Multiset.card eq
      rw [Multiset.card_map, full] at all
      exact repeats all.symm (eq ▸ nd.map (mul_right_injective₀ (nz i)))
    have nz := (root_primitive (r * m) ho.pos.ne').ne_zero ho.pos.ne'
    by_cases repeated : r ∣ m
    · obtain ⟨Y, parts, rows, all⟩ := split_repeated rp mo.pos repeated letters zero
      have again := recurse Y (fun i => root (r * m) ^ i.val)
        (fun _ => pow_ne_zero _ nz) parts rows
      rw [parts]
      simpa only [pow_one] using lift_cycles (a := 1) rp.pos mo.pos Y
        (fun i => again i _ le_rfl (all i))
    have cop := rp.coprime_iff_not_dvd.mpr repeated
    obtain ⟨Y, parts, rows, same⟩ := split_coprime rp mo.pos cop letters zero
    obtain ⟨u, sub⟩ := common_large mo md rp (choice.resolve_left repeated) cop Y rows same
      parts (by omega) (by omega)
    have again := recurse Y (fun i => (root (r * m) ^ m) ^ i.val)
      (fun _ => pow_ne_zero _ (pow_ne_zero _ nz)) parts rows
    rw [parts]
    exact Interval.assemble_slices rp mo.pos Y rows same u sub again

end ConductorDescent.SmallNorm
