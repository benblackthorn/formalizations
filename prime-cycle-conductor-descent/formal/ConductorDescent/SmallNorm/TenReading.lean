module

public import ConductorDescent.SmallNorm.TenShapes
public import ConductorDescent.SmallNorm.ResidueWeights
public import ConductorDescent.SmallNorm.EightArrays
import ConductorDescent.SmallNorm.Generators

/-!
# Reading the two full cycles

Use a phase to put the first cycle through one. Its relative
offset from the other cycle is recorded by one symbol. For the
companion the marks already fix the overall phase.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary

variable {k p q s d : ℕ} {a z ξ : ℂ} {X : Multiset ℂ}

/-- A word with one overall phase and at most one exterior phase. -/
@[expose]
def Fits (ξ : ℂ) (W : Word) (X : Multiset ℂ) : Prop :=
  ∃ a z, a * star a = 1 ∧ Eight.External z ∧ X = rowBag (fun i => a * Eight.read ξ z (W i))

private theorem place_symbol (step : s * q = 105) (x : Fin (s + 1)) (i : Fin q) :
    symbol x i.val = Eight.place (Eight.offset x) (s * i.val) := by
  have low := Nat.mul_le_mul_left s i.isLt
  rw [Nat.mul_succ, step] at low
  have pos : 0 < s := by by_contra! le; rw [Nat.eq_zero_of_le_zero le, zero_mul] at step; omega
  by_cases h : x.val < s
  · have e : (Eight.offset x).val = x.val := by
      rw [Eight.offset, dite_eq_left ⟨h, by omega⟩]
    rw [symbol, ite_eq_left h, Eight.place, e, ite_eq_right (by omega : x.val ≠ 105),
      Nat.mod_eq_of_lt (by omega)]
  have e : (Eight.offset x).val = 105 := by
    rw [Eight.offset, dite_eq_right (by simp [h])]
    rfl
  rw [symbol, ite_eq_right h, Eight.place, e, ite_eq_left rfl, Nat.mod_eq_of_lt (by omega)]

private theorem two_cycles (h : IsPrimitiveRoot ξ 105) (hk : 0 < k)
    (form : Two k p q X) (pp : p.Prime) (qp : q.Prime)
    (first : d * p = 105) (second : s * q = 105) (V : Fin (s + 1) → Word)
    (arr : ∀ x, bag (V x) = bag (fun i : Fin p => d * i.val) +
      bag (fun i : Fin q => symbol x i.val)) :
    ∃ x, Fits ξ (V x) X := by
  obtain ⟨_, _, a, ha, b, hb, rfl⟩ := form
  have : NeZero p := ⟨pp.ne_zero⟩
  have : NeZero q := ⟨qp.ne_zero⟩
  have unit := Eight.root_unit hk ha
  obtain ⟨x, z, c, hz, eq, read⟩ := Eight.free_block h qp second unit (Eight.root_unit hk hb)
  refine ⟨x, a, z, unit, hz, ?_⟩
  let F := fun i => a * Eight.read ξ z i
  have map : rowBag (fun i => a * Eight.read ξ z (V x i)) = (bag (V x)).map F := by
    rw [bag, Multiset.map_map]
    rfl
  rw [eq, map, arr, Multiset.map_add, cycle_generator (h.pow (by decide) first.symm),
    cycle_generator (h.pow (by decide) second.symm), rowBag, rowBag, bag, bag,
    Multiset.map_map, Multiset.map_map]
  congr 1
  · apply Multiset.map_congr rfl
    intro i _
    have low : d * i.val < 105 := by
      have lim := Nat.mul_le_mul_left d i.isLt
      rw [Nat.mul_succ, first] at lim
      have pos : 0 < d := by
        by_contra! lo
        rw [Nat.eq_zero_of_le_zero lo, zero_mul] at first
        omega
      omega
    dsimp only [Function.comp_apply, F]
    rw [Eight.read_base _ _ low, pow_mul]
  apply Multiset.map_congr rfl
  intro i _
  dsimp only [Function.comp_apply, F]
  rw [place_symbol second x, read, pow_mul]

theorem first_fits (h : IsPrimitiveRoot ξ 105) (hk : 0 < k)
    (form : Two k 3 7 X ∨ Two k 5 5 X) : ∃ W, First W ∧ Fits ξ W X := by
  rcases form with mixed_case | paired_case
  · obtain ⟨x, fits⟩ := two_cycles h hk mixed_case (by decide) (by decide)
      (d := 35) rfl rfl mixed (by decide +kernel)
    exact ⟨mixed x, .inl ⟨x, rfl⟩, fits⟩
  obtain ⟨x, fits⟩ := two_cycles h hk paired_case (by decide) (by decide)
    (d := 21) rfl rfl paired (by decide +kernel)
  exact ⟨paired x, .inr ⟨x, rfl⟩, fits⟩

theorem First.bound {W : Word} (word : First W) : ∀ i, W i < 210 := by
  rcases word with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> revert x <;> decide +kernel

private theorem difference (h : IsPrimitiveRoot ξ 105) (i j : ℕ) :
    ξ ^ (i % 105) * star (ξ ^ (j % 105)) = ξ ^ ((i % 105 + 105 - j % 105) % 105) := by
  rw [star_eq_inv (by decide : 105 ≠ 0) (letter_pow h.pow_eq_one),
    ← div_eq_mul_inv, residue_power h _ (Nat.mod_lt _ (by decide))]

theorem edge_value (h : IsPrimitiveRoot ξ 105) (ext : Eight.External z)
    (ha : a * star a = 1) {i j : ℕ} (hi : i < 210) (hj : j < 210) :
    residue (n := modulus) ξ weight (a * Eight.read ξ z i * star (a * Eight.read ξ z j)) =
      edge i j := by
  rw [star_mul', mul_mul_mul_comm, ha, one_mul, Eight.read, Eight.read, star_mul',
    mul_mul_mul_comm, difference h]
  have power : (ξ ^ ((i % 105 + 105 - j % 105) % 105)) ^ 105 = 1 :=
    letter_pow h.pow_eq_one
  rw [edge]
  by_cases eq : i / 105 = j / 105
  · rw [ite_eq_left eq, eq]
    split
    · rw [star_one, one_mul, one_mul, residue_at h weight (Nat.mod_lt _ (by decide))]
    rw [ext.1, one_mul, residue_at h weight (Nat.mod_lt _ (by decide))]
  rw [ite_eq_right eq, Nat.cast_zero]
  apply residue_out
  rw [mul_pow, power, mul_one]
  split_ifs <;> try omega
  · rw [one_mul, ← star_pow]
    exact fun e => ext.2 (star_injective (e.trans (star_one _).symm))
  rw [star_one, mul_one]
  exact ext.2

end ConductorDescent.SmallNorm.Time.Ten
