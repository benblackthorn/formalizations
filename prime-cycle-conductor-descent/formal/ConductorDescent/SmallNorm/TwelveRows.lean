module

public import ConductorDescent.SmallNorm.Fourteen
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.SmallNorm.PuncturePowers
import ConductorDescent.SmallNorm.TwelveLags
import ConductorDescent.SmallNorm.LagProduct
import ConductorDescent.Interval.ListCycles

/-!
# Confinement at order twelve

The punctured blocks already use thirty-fifth roots. The other row
has at most two labels modulo these roots, so its crossings are even in number.
Consequently every product lies on the base label. The two labels in
the first row coincide, leaving two possible counts at each nonidentity lag.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {a b : ℂ} {S : Finset (Fin 7)}

private theorem base_products (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 12) (pair : (A, B) ∈ legendrePairs k G)
    (form : rowBag A = cycleBag 5 a + cycleBag 7 b)
    (eq : rowBag B = punctures 5 (seventhBag S))
    (t : G) (ne : t ≠ 1) :
    let X := rowBag (correctedList A B t)
    LengthCycles k (fun q => q = 5 ∨ q = 7) X ∧ powerCount 35 1 X = 26 := by
  have left : (powerImage 35 (rowBag A)).card ≤ 2 := by
    rw [form]
    exact (labels_add _ _ _).trans (Nat.add_le_add
      (labels_cycle (by decide : Nat.Prime 5) (by decide) a)
      (labels_cycle (by decide : Nat.Prime 7) (by decide) b))
  have legal : AllLetters 35 (rowBag B) := by
    rw [eq]
    exact punctures_letters (by decide : Nat.Prime 5) (seventh_letters (dvd_refl 7) _)
  have right : (powerImage 35 (rowBag B)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
    exact (legal z hz).trans (legal w hw).symm
  have few := lag_labels ho.pos (A := A) (B := B) pair.1 pair.2.1 left right t
  have split := lengths_35 ho.pos least (five_lags ho least (by omega) pair t ne) (by omega)
  have colors (x : G) : A x ^ 35 = a ^ 35 ∨ A x ^ 35 = b ^ 35 := by
    have mem : A x ∈ rowBag A := Multiset.mem_map_of_mem _ (mem_univ_val _)
    rw [form] at mem
    rcases Multiset.mem_add.mp mem with h | h
    · left
      rw [show 35 = 5 * 7 by rfl, pow_mul, cycle_power (by decide : Nat.Prime 5) h, pow_mul]
    right
    rw [show 35 = 7 * 5 by rfl, pow_mul, cycle_power (by decide : Nat.Prime 7) h, pow_mul]
  have parity := two_labels ho.pos (A := A) pair.1 colors t
  have cap : 7 ≤ powerCount 35 (b ^ 35) (rowBag A) := by
    rw [form, powerCount_add, count_full (by decide : Nat.Prime 7) (by decide) b,
      ite_eq_left rfl]
    exact Nat.le_add_left _ _
  have low := overlap_bound ho.pos.ne' (A := A) pair.1 35 (b ^ 35) t
  have count : powerCount 35 1 (rowBag B) = Fintype.card G := by
    rw [← card_rowBag B, ← Multiset.card_map (· ^ 35)]
    apply Multiset.count_eq_card.mpr
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
    exact (legal _ hw).symm
  have high := overlap_bound ho.pos.ne' (A := B) pair.2.1 35 1 t
  have bound := powerCount_le 35 1 (products t B)
  rw [products, card_rowBag, ← products] at bound
  refine ⟨split, twelve_base split (by rw [corrected_length, size]) ?_ ?_⟩
  all_goals rw [corrected_count]; omega

/-- The first row has one label modulo the thirty-fifth roots. At each
nonidentity lag the corrected seventh-power agreement count is eight or
twenty-two. -/
theorem twelve_rows (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 12) (pair : (A, B) ∈ legendrePairs k G)
    (form : rowBag A = cycleBag 5 a + cycleBag 7 b)
    (eq : rowBag B = punctures 5 (seventhBag S)) :
    a ^ 35 = b ^ 35 ∧ ∀ t : G, t ≠ 1 →
      powerCount 7 1 (rowBag (correctedList A B t)) = 8 ∨
      powerCount 7 1 (rowBag (correctedList A B t)) = 22 := by
  have base := base_products ho least size pair form eq
  constructor
  · have same (x y : G) : A x ^ 35 = A y ^ 35 := by
      by_cases e : x = y
      · rw [e]
      have h := (base _ (mt inv_mul_eq_one.mp e)).2
      rw [corrected_count] at h
      have bound := powerCount_le 35 1 (products (x⁻¹ * y) B)
      rw [products, card_rowBag, ← products] at bound
      simpa only [mul_inv_cancel_left] using full_matches ho.pos (A := A) pair.1
        (t := x⁻¹ * y) (m := 35) (by omega) x
    have left : a ∈ rowBag A := by
      rw [form, ← recover_puncture (by decide : Nat.Prime 5)]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_cons_self _ _))
    have right : b ∈ rowBag A := by
      rw [form, ← recover_puncture (by decide : Nat.Prime 7)]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_cons_self _ _))
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp left
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp right
    exact same x y
  intro t ne
  obtain ⟨split, full⟩ := base t ne
  exact twelve_counts ho.pos split (by rw [corrected_length, size]) full
    (lag_product ho.pos pair.1 pair.2.1 t) (by rw [corrected_count]; omega)

end ConductorDescent.SmallNorm
