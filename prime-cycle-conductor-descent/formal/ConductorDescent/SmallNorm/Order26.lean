module

public import ConductorDescent.SmallNorm.SevenPartitions
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.SmallNorm.Nonzero
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.Interval.ListCycles

/-!
# Two thirteen-blocks at order twenty-six

Every corrected lag contributes at most two projected letters. Their
labels lie among one and a single inverse pair. The row energy requires
fifty-two such letters by the cubic identity, but only fifty fit.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)} {X Y : Multiset ℂ} {a b : ℂ}

private theorem too_few (ho : Odd k) (least : 7 = k.minFac)
    {η : ℂ} (hη : η ∈ roots k)
    (letters : AllLetters k X) (short : X.card ≤ 50)
    (labels : ∀ z ∈ X, ThreeLabels η z) (eq : X.sum = 26 + 13 * η + 13 * star η) : False := by
  let R : Multiset ℂ := Multiset.replicate 26 1 + Multiset.replicate 13 η +
    Multiset.replicate 13 (star η)
  have cases : ∀ z ∈ R, ThreeLabels η z := by
    intro z hz
    simp only [R, Multiset.mem_add, Multiset.mem_replicate] at hz
    rcases hz with (h | h) | h
    · exact .inl h.2
    · exact .inr (.inl h.2)
    exact .inr (.inr h.2)
  have unit : η * star η = 1 := by simpa using unit_power ho.pos hη 1
  have hR : AllLetters k R := by
    intro z hz
    rcases cases z hz with rfl | rfl | rfl
    · exact one_pow k
    · exact hη
    change star η ^ k = 1
    rw [← star_pow, hη, star_one]
  have sum : X.sum = R.sum := by
    simp only [eq, R, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  have len := three_labels_card ho.pos (by omega) letters hR sum unit labels cases
  have n : R.card = 52 := by simp [R]
  omega

private theorem only_two (ho : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 26)
    (pair : (A, B) ∈ legendrePairs k G) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (first : rowBag A = cycleBag 13 a + cycleBag 13 b)
    (tail : Two k 11 11 Y) (eq : rowBag B = seventhBag S + Y)
    (t : G) (ne : t ≠ 1) :
    ∃ L : Multiset ℂ, AllLetters k L ∧ L.card ≤ 2 ∧
      ((rowBag (correctedList A B t)).map (· ^ 13)).sum = (13 : ℕ) * (L.sum : ℂ) ∧
      ∀ z ∈ L, ThreeLabels (a ^ 13 * star (b ^ 13)) z := by
  have left : (powerImage 1001 (rowBag A)).card ≤ 2 := by
    rw [first]
    exact (labels_add _ _ _).trans (Nat.add_le_add
      (labels_cycle (by decide : Nat.Prime 13) (by decide) _)
      (labels_cycle (by decide : Nat.Prime 13) (by decide) _))
  have right (m : ℕ) (sd : 7 ∣ m) (ed : 11 ∣ m) : (powerImage m (rowBag B)).card ≤ 3 := by
    rw [eq]
    exact extra_labels sd (tail.labels (by decide) (by decide) ed ed)
  have few := lag_labels ho.pos pair.1 pair.2.1 left (right 1001 (by decide) (by decide)) t
  have cyc := Interval.corrected_cycles ho least (.inr (.inr ⟨le_rfl, by omega⟩)) pair ne
  have lens := lengths_1001 ho.pos least cyc (few.trans (by decide))
  obtain ⟨L, letters, len, _, sum, hit⟩ := projection_thirteen lens
    (.inl (by rw [Interval.corrected_length, n]))
  refine ⟨L, letters, len, by simpa using sum, ?_⟩
  intro z hz
  obtain ⟨u, hu, rfl, sub⟩ := hit z hz
  exact projected_labels ho.pos (by decide : Nat.Prime 13) ha hb first pair.2.1
    (by decide : Nat.Coprime 13 77) (right 77 (by decide) (by decide)) (by decide) t hu sub

private theorem thirteen_blocks (ho : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 26)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0)
    (first : Two k 13 13 (rowBag A)) (tail : Two k 11 11 Y)
    (eq : rowBag B = seventhBag S + Y) : False := by
  obtain ⟨_, _, a, ha, b, hb, form⟩ := first
  obtain ⟨L, letters, len, energy, labels⟩ := projected_list ho.pos (A := A) (B := B)
    pair.1 pair.2.1 13 2 (ThreeLabels (a ^ 13 * star (b ^ 13)))
    (only_two ho least n pair ha hb form tail eq)
  have rem : LengthCycles k (· = 11) Y := by
    obtain ⟨ed, _, c, hc, d, hd, h⟩ := tail
    rw [h]
    apply LengthCycles.cons _ _ (by decide) ed hc (P := (· = 11)) rfl
    simpa only [add_zero] using LengthCycles.cons 11 d (by decide) ed hd (P := (· = 11)) rfl
      LengthCycles.nil
  have vanish := rem.powered (u := 13) (by rintro _ _ _ rfl; decide)
  have two := (partner ho.pos pair zero).2
  change (rowBag B).sum * star (rowBag B).sum = 2 at two
  rw [eq, Multiset.sum_add, cycles_zero rem.cycles, add_zero] at two
  have d := projected_seventh (by decide : Nat.Prime 13) (by decide) two
  rw [n] at len
  refine too_few ho least (letter_product_star (letter_pow ha) (letter_pow hb))
    letters len labels ?_
  rw [← row_power A, ← row_power B, form, eq, Multiset.map_add, Multiset.map_add,
    Multiset.sum_add, Multiset.sum_add, vanish, add_zero, d,
    collapse (by decide : Nat.Prime 13), collapse (by decide : Nat.Prime 13),
    star_add, star_mul', star_mul', star_natCast] at energy
  push_cast at energy
  rw [star_mul', star_star]
  linear_combination energy / 13 + 13 * (unit_power ho.pos ha 13) + 13 * (unit_power ho.pos hb 13)

/-- No vanishing row at order twenty-six when seven is the least prime. -/
theorem seven_at_26 (ho : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 26)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  obtain ⟨first, a, ha, S, part, Y, rest, eq⟩ := seven_partitions ho least (by omega) pair zero
  have size := card_rowBag A
  have h : Two k 13 13 (rowBag A) := by
    rcases first with h | h | h | h
    · omega
    · omega
    · omega
    exact h.2
  have len := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, seventh_card] at len
  have options := part.size
  have tail : Two k 11 11 Y := by
    rcases rest with h | h | h | h | h
    · omega
    · omega
    · omega
    · exact h.2
    omega
  exact thirteen_blocks ho least n (phase_second ho.pos pair ha) zero h tail eq

end ConductorDescent.SmallNorm
