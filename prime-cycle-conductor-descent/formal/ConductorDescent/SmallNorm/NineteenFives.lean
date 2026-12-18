module

public import ConductorDescent.SmallNorm.NineteenMoments
public import ConductorDescent.SmallNorm.ThreePentagons
public import ConductorDescent.SmallNorm.Agreements
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.SmallNorm.Fourteen
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.Interval.ListCycles

/-!
# Agreement counts for the three equal pentagons

Fifteen sites with a common fifth power force at least thirteen
corrected fifth-power agreements at every lag. This eliminates
the partition with seven-cycles. Eight pentagons give too few
seventh-power agreements in total.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k : ℕ} {G : Type u} [CommGroup G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)} {X Y : Multiset ℂ} {a : ℂ}

omit [CommGroup G] in
theorem repeated_label (ha : a ≠ 0) (len : Y.card = 15)
    (same : ∀ z ∈ Y, z ^ 5 = a ^ 5) (eq : rowBag B = seventhBag S + Y)
    (card : S.card = 4) {b c : ℂ} (nb : b ≠ 0) (nc : c ≠ 0)
    (form : Y = cycleBag 5 a + (cycleBag 5 b + cycleBag 5 c))
    (ab : a ^ 5 = b ^ 5) (ac : a ^ 5 = c ^ 5) :
    61 ≤ agreements 7 (rowBag B) := by
  have low (z) (hz : z ∈ Y) : 3 ≤ powerCount 7 (z ^ 7) Y := by
    have hit (x : ℂ) (nx : x ≠ 0) (h : a ^ 5 = x ^ 5) :
        1 ≤ powerCount 7 (z ^ 7) (cycleBag 5 x) :=
      Multiset.count_pos.mpr (Multiset.mem_map_of_mem _
        (cycle_mem (by decide) nx ((same z hz).trans h)))
    have := hit a ha rfl
    have := hit b nb ab
    have := hit c nc ac
    rw [form, powerCount_add, powerCount_add]
    omega
  have bound := agreements_min low
  rw [len] at bound
  rw [eq]
  apply le_trans _ (agreements_add _ _ _)
  rw [agreements_seventh, card]
  omega

omit [CommGroup G] in
theorem first_label (l : Three k 5 7 7 (rowBag A)) : 103 ≤ agreements 7 (rowBag A) := by
  obtain ⟨_, x, _, _, ⟨_, _, y, _, z, _, rfl⟩, form⟩ := l
  have intro := agreements_lower 7 (cycleBag 5 x)
  rw [card_cycleBag] at intro
  rw [form]
  refine le_trans ?_ (agreements_add _ _ _)
  change 5 + 98 ≤ _
  refine Nat.add_le_add intro (le_trans ?_ (agreements_add _ _ _))
  rw [agreements_cycle (by decide), agreements_cycle (by decide)]

theorem exclude_three_fives (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G = 19)
    (pair : (A, B) ∈ legendrePairs k G) (l : Three k 5 7 7 (rowBag A))
    (F : SevenFrame (seventhBag S) true) (card : S.card = 4)
    (r : Three k 5 5 5 Y) (eq : rowBag B = seventhBag S + Y) : False := by
  have law := four_rectangle ho least size pair l r eq
  obtain ⟨_, a, ha, _, ⟨_, _, b, hb, c, hc, rfl⟩, form⟩ := r
  obtain ⟨ab, ac⟩ := three_equal size ho law F ha hb hc (by rwa [← form])
  have fp : Nat.Prime 5 := by decide
  have sp : Nat.Prime 7 := by decide
  have len : Y.card = 15 := by simp [form, card_cycleBag]
  have same (z) (hz : z ∈ Y) : z ^ 5 = a ^ 5 := by
    rw [form] at hz
    rcases Multiset.mem_add.mp hz with h | h
    · exact cycle_power fp h
    exact (Multiset.mem_add.mp h).elim
      (fun h => (cycle_power fp h).trans ab.symm) (fun h => (cycle_power fp h).trans ac.symm)
  have low := repeated_label (letter_ne_zero ho.pos.ne' ha) len same eq card
    (letter_ne_zero ho.pos.ne' hb) (letter_ne_zero ho.pos.ne' hc) form ab ac
  have floor := first_label l
  have left := l.labels fp sp sp (by decide : 5 ∣ 35) (by decide) (by decide)
  have right : (powerImage 35 (rowBag B)).card ≤ 2 := by
    rw [eq]
    apply extra_labels (p := 1) (by decide : 7 ∣ 35)
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hu)
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hv)
    change x ^ (5 * 7) = y ^ (5 * 7)
    rw [pow_mul, pow_mul, same x hx, same y hy]
  have many : 15 ≤ powerCount 5 (a ^ 5) (rowBag B) := by
    rw [eq, form, powerCount_add, powerCount_add, powerCount_add, powerCount_cycle fp,
      ab, powerCount_cycle fp, ← ab, ac, powerCount_cycle fp]
    omega
  have cap (t : G) (ne : t ≠ 1) : powerCount 7 1 (rowBag (correctedList A B t)) ≤ 8 := by
    have few := lag_labels (A := A) (B := B) ho.pos pair.1 pair.2.1 left right t
    have h := lengths_35 ho.pos least (five_lags ho least size.le pair t ne)
      (few.trans_lt (by decide))
    obtain ⟨f, s, mass, lim, count⟩ := counts_35 ho.pos h
    rw [corrected_length, size] at mass
    rw [corrected_count] at lim
    have overlap := overlap_bound (A := B) ho.pos.ne' pair.2.1 5 (a ^ 5) t
    omega
  have := agreements_limit (A := A) (B := B) ho.pos pair.1 pair.2.1 7 cap
  omega

end ConductorDescent.SmallNorm
