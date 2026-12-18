module

public import ConductorDescent.SmallNorm.AgreementClosure
import ConductorDescent.SmallNorm.Labels
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# Which shifts have twenty-two agreements?

Two pentagons and one seven-block give at most ninety-seven ordered
pairs of sites agreeing in seventh power, counting the diagonal. A
large shift therefore forces a constant second projection. The literal
companion needs a large shift and the punctured one cannot have one.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)} {Y : Multiset ℂ}

theorem maximal_agreements (hk : 0 < k) (row : IsRow k B)
    (many : Fintype.card G * Fintype.card G ≤ agreements m (rowBag B)) : Confined m B := by
  have le (t : G) (_ : t ∈ univ) : powerCount m 1 (products t B) ≤ Fintype.card G :=
    (powerCount_le _ _ _).trans_eq (card_rowBag _)
  have full := (sum_eq_sum_iff_of_le le).mp (le_antisymm (sum_le_sum le) (by
    rw [sum_const, card_univ, smul_eq_mul, agreement_total hk row]
    exact many))
  intro x y
  simpa using full_matches hk row (full (x⁻¹ * y) (mem_univ _)).ge x

omit [Group G] in
private theorem upper (hk : 0 < k) (size : Fintype.card G = 17)
    (l : Three k 5 5 7 (rowBag A)) : agreements 7 (rowBag A) ≤ 97 := by
  obtain ⟨_, a, ha, _, ⟨_, _, b, hb, c, _, rfl⟩, eq⟩ := l
  have bound (z : ℂ) :
      powerCount 7 z (rowBag A) ≤ 2 + (if z = c ^ 7 then 1 else 0) * 7 := by
    have small (x : ℂ) (hx : x ∈ roots k) : powerCount 7 z (cycleBag 5 x) ≤ 1 :=
      powerCount_other hk.ne' (by decide) (by decide) (by decide) z hx
    have left := small a ha
    have right := small b hb
    rw [eq, powerCount_add, powerCount_add, count_full (by decide) (dvd_refl 7)]
    simp only [eq_comm (a := c ^ 7)]
    split <;> omega
  have most := bound (c ^ 7)
  rw [ite_eq_left rfl] at most
  have sum := sum_le_sum (s := univ) fun i _ => bound (A i ^ 7)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, size, ← sum_mul,
    ← powerCount_row] at sum
  rw [agreements, rowBag, Multiset.map_map]
  change (∑ i, powerCount 7 (A i ^ 7) (rowBag A)) ≤ 97
  omega

private theorem high_constant (hk : 0 < k) (size : Fintype.card G = 17)
    (hA : IsRow k A) (hB : IsRow k B) (l : Three k 5 5 7 (rowBag A))
    (all : ∀ t, t ≠ 1 → score A B t = 24) : Confined 7 B := by
  have := upper hk size l
  have := score_large_total hk size hA hB all
  exact maximal_agreements hk hB (by rw [size]; omega)

theorem literal_high (hk : 0 < k) (size : Fintype.card G = 17)
    (hA : IsRow k A) (hB : IsRow k B) (rows : SeventeenRows k A B)
    (l : Three k 5 5 7 (rowBag A)) (three : S.card = 3)
    (r : Two k 7 7 Y) (eq : rowBag B = seventhBag S + Y) :
    Confined 7 B ∧ ∀ t, t ≠ 1 → score A B t = 24 := by
  have large : ∃ t, t ≠ 1 ∧ 24 ≤ score A B t := by
    by_contra! no
    have limit := score_small_total hk size hA hB rows no
    obtain ⟨_, _, _, _, ⟨_, _, _, _, c, _, rfl⟩, form⟩ := l
    have floor : 7 ≤ powerCount 7 (c ^ 7) (rowBag A) := by
      rw [form, powerCount_add, powerCount_add, powerCount_cycle (by decide)]
      omega
    have left := agreements_one_label 7 (c ^ 7) A
    have count := Nat.mul_le_mul floor (show 6 ≤ powerCount 7 (c ^ 7) (rowBag A) - 1 by omega)
    obtain ⟨_, _, x, _, y, _, rfl⟩ := r
    have right := agreements_add 7 (seventhBag S) (cycleBag 7 x + cycleBag 7 y)
    rw [agreements_seventh, three, ← eq] at right
    have tail := agreements_add 7 (cycleBag 7 x) (cycleBag 7 y)
    rw [agreements_cycle (by decide), agreements_cycle (by decide)] at tail
    omega
  obtain ⟨t, ne, high⟩ := large
  have all := score_global hk size hA hB rows ne high
  exact ⟨high_constant hk size hA hB l all, all⟩

theorem punctured_low (hk : 0 < k) (size : Fintype.card G = 17)
    (hA : IsRow k A) (hB : IsRow k B) (rows : SeventeenRows k A B)
    (l : Three k 5 5 7 (rowBag A)) {b : ℂ} (hb : b ∈ roots k)
    (eq : rowBag B = punctures 5 (seventhBag S) + cycleBag 5 b) :
    ∀ t, t ≠ 1 → score A B t < 24 := by
  intro t ne
  by_contra! high
  have same := high_constant hk size hA hB l (score_global hk size hA hB rows ne high)
  have cap : (powerImage 7 (rowBag B)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hv
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hu
    exact same i j
  have sub : cycleBag 5 b ≤ rowBag B := by rw [eq]; exact le_add_self
  have small := (card_le_card (labels_mono 7 sub)).trans cap
  rw [labels_exact hk hb (by decide) (by decide)] at small
  omega

end ConductorDescent.SmallNorm
