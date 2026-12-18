module

public import ConductorDescent.Interval.SevenBase
import ConductorDescent.Boundary.Slices
import ConductorDescent.Interval.ListCycles

/-!
# Splitting eighteen letters

The two corrections allow equality in the three-prime bound at eleven.
Higher primes are removed by the same argument. Repeated prime layers
are separated by the power basis, with no loss in the bound. The
support condition is needed only when all three of the smallest
odd primes occur.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {k : ℕ} {X : Multiset ℂ}

/-- A common rotation into a restricted set of cubes suffices at 105.
No support condition is needed unless the alphabet contains μ₁₀₅. -/
theorem split_supported (ko : Odd k) (dv : 3 ∣ k)
    (test : 105 ∣ k → ∃ S, Restricted S ∧ ∃ θ : ℂ, θ ≠ 0 ∧ ∀ z ∈ X, (θ * z) ^ 3 ∈ S)
    (letters : AllLetters k X) (van : X.sum = 0)
    (small : X.card ≤ 18) (repeats : X.card = 18 → ¬ X.Nodup) : Cycles k X := by
  induction k using Nat.strong_induction_on generalizing X with
  | ind k lower =>
    rcases split_factor ko dv with ⟨q, only⟩ | rfl | ⟨r, m, rp, rfl, md, choice⟩
    · exact cycles_of_two_primes ko.pos only letters van
    · obtain ⟨S, h, θ, nz, sub⟩ := test dvd_rfl
      exact split_base letters van small repeats h nz sub
    have mo := ko.of_dvd_nat (Nat.dvd_mul_left m r)
    have lt : m < r * m := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right rp.one_lt mo.pos
    have recurse (Y : Fin r → Multiset ℂ) (f : Fin r → ℂ) (nz : ∀ i, f i ≠ 0)
        (parts : X = ∑ i, (Y i).map (fun z => f i * z)) (rows : ∀ i, AllLetters m (Y i))
        (i) (Z : Multiset ℂ) (le : Z ≤ Y i) (zero : Z.sum = 0) : Cycles m Z := by
      have sub : Z.map (fun z => f i * z) ≤ X := by
        rw [parts]
        exact (Multiset.map_le_map le).trans
          (single_le_sum (f := fun j => (Y j).map (fun z => f j * z))
            (fun _ _ => zero_le) (mem_univ i))
      have size := (Multiset.card_le_card sub).trans small
      rw [Multiset.card_map] at size
      have support (hd : 105 ∣ m) :
          ∃ S, Restricted S ∧ ∃ θ : ℂ, θ ≠ 0 ∧ ∀ z ∈ Z, (θ * z) ^ 3 ∈ S := by
        obtain ⟨S, h, θ, ne, fit⟩ := test (dvd_mul_of_dvd_right hd r)
        refine ⟨S, h, θ * f i, mul_ne_zero ne (nz i), fun z hz => ?_⟩
        rw [mul_assoc]
        exact fit _ (Multiset.mem_of_le sub (Multiset.mem_map_of_mem _ hz))
      refine lower m lt mo md support (fun z hz => rows i z (Multiset.mem_of_le le hz))
        zero size ?_
      intro full nd
      have eq := Multiset.eq_of_le_of_card_le sub (by rw [Multiset.card_map, full]; exact small)
      have all := congrArg Multiset.card eq
      rw [Multiset.card_map, full] at all
      exact repeats all.symm (eq ▸ nd.map (mul_right_injective₀ (nz i)))
    have nz := (root_primitive (r * m) ko.pos.ne').ne_zero ko.pos.ne'
    by_cases repeated : r ∣ m
    · obtain ⟨Y, parts, rows, all⟩ := split_repeated rp mo.pos repeated letters van
      have again := recurse Y (fun i => root (r * m) ^ i.val)
        (fun _ => pow_ne_zero _ nz) parts rows
      rw [parts]
      simpa only [pow_one] using lift_cycles (a := 1) rp.pos mo.pos Y
        (fun i => again i _ le_rfl (all i))
    have large := choice.resolve_left repeated
    have cop := rp.coprime_iff_not_dvd.mpr repeated
    obtain ⟨Y, parts, rows, same⟩ := split_coprime rp mo.pos cop letters van
    obtain ⟨u, sub⟩ := common_large mo md rp large cop Y rows same parts small repeats
    have again := recurse Y (fun i => (root (r * m) ^ m) ^ i.val)
      (fun _ => pow_ne_zero _ (pow_ne_zero _ nz)) parts rows
    rw [parts]
    exact assemble_slices rp mo.pos Y rows same u sub again

/-- A vanishing list of at most eighteen letters with a repetition at
equality splits into prime cycles for every odd alphabet divisible by
three and not by seven. -/
theorem split (ko : Odd k) (dv : 3 ∣ k) (none7 : ¬ 7 ∣ k)
    (letters : AllLetters k X) (van : X.sum = 0)
    (small : X.card ≤ 18) (repeats : X.card = 18 → ¬ X.Nodup) : Cycles k X := by
  exact split_supported ko dv (fun h => (none7 ((by decide : 7 ∣ 105).trans h)).elim)
    letters van small repeats

end ConductorDescent.Interval.Triangles
