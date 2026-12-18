module

public import ConductorDescent.SmallNorm.CyclicPositions
public import ConductorDescent.SmallNorm.CosetWeights
import ConductorDescent.SmallNorm.Labels
import ConductorDescent.SmallNorm.Generators
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test

/-!
# Signed integer weights for a single lag

Once the time equations leave only a few assignments, a lag
can be tested directly. The weights are extended by zero outside
the base coset. The pairing with the known row can be evaluated
in the finite exponent coordinates.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Boundary Finset

universe u

variable {G : Type u} [CommGroup G] [Fintype G] {ξ : ℂ} {w : ℕ → ℤ}
  {k n s p : ℕ} {A B : G → ℂ} {t : Fin n ≃ G} {a b : Fin n}

/-- Interpretation on the base, extended by zero. -/
noncomputable def value (ξ : ℂ) (w : ℕ → ℤ) (z : ℂ) : ℤ := by
  classical
  exact if h : ∃ i : Fin 105, ξ ^ i.val = z then w h.choose.val else 0

theorem value_power (h : IsPrimitiveRoot ξ 105) (w : ℕ → ℤ) (i : ℕ) :
    value ξ w (ξ ^ i) = w (i % 105) := by
  classical
  let j : Fin 105 := ⟨i % 105, Nat.mod_lt _ (by decide)⟩
  have hit : ∃ l : Fin 105, ξ ^ l.val = ξ ^ i := ⟨j, mod_power h i⟩
  have eq : hit.choose.val = i % 105 := h.pow_inj hit.choose.isLt j.isLt
    (hit.choose_spec.trans (mod_power h i).symm)
  rw [value, dite_eq_left hit, eq]

/-- The three cycle checks for an integral weight. -/
@[expose]
def IntegralTest (w : ℕ → ℤ) : Prop :=
  (∀ i : Fin 105, ∑ j : Fin 3, w ((i.val + 35 * j.val) % 105) = 0) ∧
  (∀ i : Fin 105, ∑ j : Fin 5, w ((i.val + 21 * j.val) % 105) = 0) ∧
  (∀ i : Fin 105, ∑ j : Fin 7, w ((i.val + 15 * j.val) % 105) = 0)

private theorem mapped_sum {I : Type*} [Fintype I] (F : ℂ → ℤ) (Y : I → ℂ) :
    ((rowBag Y).map F).sum = ∑ i, F (Y i) := by
  rw [rowBag, Multiset.map_map]
  rfl

private theorem cycle (h : IsPrimitiveRoot ξ 105) (step : 105 = s * p) (nz : p ≠ 0)
    (ok : ∀ i : Fin 105, ∑ j : Fin p, w ((i.val + s * j.val) % 105) = 0)
    (i : Fin 105) : ((cycleBag p (ξ ^ i.val)).map (value ξ w)).sum = 0 := by
  have : NeZero p := ⟨nz⟩
  rw [cycle_generator (h.pow (by decide) step), mapped_sum]
  simp only [← pow_mul, ← pow_add, value_power h, ok]

theorem IntegralTest.weight (test : IntegralTest w) (h : IsPrimitiveRoot ξ 105) :
    CosetWeight (value ξ w) := by
  constructor
  · intro z hz
    have miss : ¬ ∃ i : Fin 105, ξ ^ i.val = z := by
      rintro ⟨i, rfl⟩
      exact hz (letter_pow h.pow_eq_one)
    rw [value, dite_eq_right miss]
  intro q prime dv z hz
  obtain ⟨j, lo, rfl⟩ := h.eq_pow_of_pow_eq_one hz
  have lengths : q = 3 ∨ q = 5 ∨ q = 7 := by
    rw [show 105 = 3 * (5 * 7) by decide, prime.dvd_mul, prime.dvd_mul] at dv
    exact dv.imp ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp)
      (Or.imp ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp)
        ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp))
  rcases lengths with rfl | rfl | rfl
  · exact cycle h (s := 35) rfl prime.ne_zero test.1 ⟨j, lo⟩
  · exact cycle h (s := 21) rfl prime.ne_zero test.2.1 ⟨j, lo⟩
  exact cycle h (s := 15) rfl prime.ne_zero test.2.2 ⟨j, lo⟩

/-- The companion’s weighted contribution for base exponents below
105, including both corrections. -/
@[expose]
def lagScore (w : ℕ → ℤ) (W : Fin n → ℕ) (next : Fin n → Fin n) : ℤ :=
  (∑ i, w ((W i + 105 - W (next i)) % 105)) + (w 0 + w 0)

/-- A nonzero time shift. For a bijective numbering x, next gives the
induced site permutation. -/
@[expose]
def Shift (x : Fin n → ℕ) (next : Fin n → Fin n) (s : ℕ) : Prop :=
  0 < s ∧ s < n ∧ ∀ i, x (next i) = (x i + s) % n

omit [Fintype G] in
theorem shifted {x : Fin n ≃ Fin n} (num : Numbered t a b x) {next : Fin n → Fin n}
    (shift : Shift (fun i => (x i).val) next s) :
    (t b / t a) ^ s ≠ 1 ∧ ∀ i, t i * (t b / t a) ^ s = t (next i) := by
  constructor
  · intro eq
    have dv := orderOf_dvd_of_pow_eq_one eq
    rw [num.1] at dv
    exact (Nat.not_le_of_lt shift.2.1) (Nat.le_of_dvd shift.1 dv)
  intro i
  apply (Equiv.divRight (t a)).injective
  rw [Equiv.divRight_apply, Equiv.divRight_apply, mul_div_right_comm,
    num.2 i, num.2 (next i), ← pow_add,
    show (x (next i)).val = ((x i).val + s) % n from shift.2.2 i]
  exact pow_eq_pow_iff_modEq.mpr (by rw [num.1]; exact (Nat.mod_modEq _ _).symm)

theorem weighted_lag (ho : Odd k) (pair : (A, B) ∈ legendrePairs k G)
    (left : (powerImage 105 (rowBag A)).card ≤ 3)
    {W : Fin n → ℕ} (h : IsPrimitiveRoot ξ 105) (word : ∀ i, B (t i) = ξ ^ W i)
    (bound : ∀ i, W i < 105) {x : Fin n ≃ Fin n} (num : Numbered t a b x)
    {next : Fin n → Fin n} (shift : Shift (fun i => (x i).val) next s)
    (test : IntegralTest w) :
    (∑ y, value ξ w (A y * star (A (y * (t b / t a) ^ s)))) + lagScore w W next = 0 := by
  let g := (t b / t a) ^ s
  have base (i : G) : B i ^ 105 = 1 := by
    obtain ⟨i, rfl⟩ := t.surjective i
    rw [word]
    exact letter_pow h.pow_eq_one
  have right : (powerImage 105 (rowBag B)).card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz u hu
    rw [powerImage, rowBag, Multiset.map_map] at hz hu
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hu)
    exact (base i).trans (base j).symm
  obtain ⟨ne, step⟩ := shifted num shift
  have row := Interval.corrected_row (P := (A, B)) pair.1 pair.2.1 g
  have hit := (test.weight h).vanish ho (letters_rowBag _ row) (Interval.corrected_zero pair ne)
    ((lag_labels ho.pos pair.1 pair.2.1 left right g).trans (by decide))
  rw [mapped_sum] at hit
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at hit
  change value ξ w 1 + (∑ y, value ξ w (A y * star (A (y * g)))) +
    (value ξ w 1 + ∑ y, value ξ w (B y * star (B (y * g)))) = 0 at hit
  have score (i : Fin n) : value ξ w (B (t i) * star (B (t i * g))) =
      w ((W i + 105 - W (next i)) % 105) := by
    have legal : IsRow k B := pair.2.1
    rw [star_eq_inv ho.pos.ne' (legal _), ← div_eq_mul_inv, word, show t i * g = _
      from step i, word, ← residue_power h _ (bound _), value_power h, Nat.mod_mod]
  have one : value ξ w 1 = w 0 := by rw [← pow_zero ξ, value_power h]
  rw [← Equiv.sum_comp t (fun y => value ξ w (B y * star (B (y * g))))] at hit
  simp only [score, one] at hit
  unfold lagScore
  rw [← add_assoc]
  rw [add_add_add_comm, add_comm _ (w 0), add_comm _ (w 0)]
  exact hit

end ConductorDescent.SmallNorm.Time
