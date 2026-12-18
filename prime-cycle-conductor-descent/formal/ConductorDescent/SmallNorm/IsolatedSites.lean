module

public import ConductorDescent.SmallNorm.TimeMoments
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# Positions selected by a power

If just one position has a given power, a ratio to a bag of roots
of that order reads off the position directly. For a pentagon
opposite a partial seven and one full block, choose the power to
be divisible by seven and by the length of the full block.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m s : ℕ} {D : Multiset ℂ} {b c w d : ℂ}
  {G : Type u} [Fintype G] {B : G → ℂ} {i : G}

/-- The only position with this projected label. -/
@[expose]
def Isolated (m : ℕ) (B : G → ℂ) (w : ℂ) (i : G) : Prop :=
  B i = w ∧ ∀ j, B j ^ m = w ^ m → j = i

/-- Neither the chosen label nor its inverse meets the other blocks. -/
@[expose]
def Avoids (m : ℕ) (c w : ℂ) : Prop :=
  w ^ m ≠ 1 ∧ w ^ m ≠ c ^ m ∧ (w ^ m)⁻¹ ≠ c ^ m

theorem separate_label (legal : AllLetters m D) (sp : s.Prime) (dv : s ∣ m)
    (eq : rowBag B = D + (cycleBag 5 b + cycleBag s c))
    (j : G) (ne : B j ^ m ≠ 1) (away : B j ^ m ≠ c ^ m) : B j ∈ cycleBag 5 b := by
  have mem : B j ∈ rowBag B := Multiset.mem_map_of_mem B (mem_univ_val _)
  rw [eq] at mem
  have tail := (Multiset.mem_add.mp mem).resolve_left (fun h => ne (legal _ h))
  apply (Multiset.mem_add.mp tail).resolve_right
  intro hit
  obtain ⟨v, e⟩ := dv
  exact away (by rw [e, pow_mul, pow_mul, cycle_power sp hit])

theorem isolated_site (hk : 0 < k) (hb : b ∈ roots k) (cop : Nat.Coprime 5 m)
    (legal : AllLetters m D) (sp : s.Prime) (dv : s ∣ m)
    (eq : rowBag B = D + (cycleBag 5 b + cycleBag s c))
    (mem : w ∈ cycleBag 5 b) (out : Avoids m c w) : ∃ i, Isolated m B w i := by
  have cap : powerCount m (w ^ m) (rowBag B) ≤ 1 := by
    have zero : powerCount m (w ^ m) D = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro hit
      obtain ⟨x, hx, e⟩ := Multiset.mem_map.mp hit
      exact out.1 (e.symm.trans (legal _ hx))
    rw [eq, powerCount_add, zero, zero_add, powerCount_add, count_full sp dv,
      ite_eq_right out.2.1.symm, add_zero, count_coprime hk hb (by decide) cop]
    split <;> decide
  have hit : w ∈ rowBag B := by
    rw [eq]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl mem)))
  obtain ⟨j, _, value⟩ := Multiset.mem_map.mp hit
  rw [power_sites] at cap
  exact ⟨j, value, fun i h => card_le_one.mp cap _
    (mem_filter.mpr ⟨mem_univ _, h⟩) _ (mem_filter.mpr ⟨mem_univ _, by rw [value]⟩)⟩

theorem target_label (legal : AllLetters m D) {z : ℂ} (hz : z ≠ 0) (x : ℂ)
    (hit : z * x ∈ D) : x ^ m = (z ^ m)⁻¹ := by
  have eq : (z * x) ^ m = 1 := legal _ hit
  rw [mul_pow, mul_comm] at eq
  exact (mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ hz)).mp eq

variable [CommGroup G]

theorem Isolated.targets_at (only : Isolated m B w i) (legal : AllLetters m D)
    (hd : d ∈ roots m) (nd : d ≠ 0) (nw : w ≠ 0) :
    targets B D (d / w) = i ^ D.count d := by
  rw [targets, prod_eq_single_of_mem i (mem_univ i)]
  · rw [only.1, div_mul_cancel₀ _ nw]
  intro j _ diff
  have miss : d / w * B j ∉ D := by
    intro hit
    have h := target_label legal (div_ne_zero nd nw) _ hit
    rw [div_pow, show d ^ m = 1 from hd, one_div, inv_inv] at h
    exact diff (only.2 _ h)
  rw [Multiset.count_eq_zero.mpr miss, pow_zero]

end ConductorDescent.SmallNorm
