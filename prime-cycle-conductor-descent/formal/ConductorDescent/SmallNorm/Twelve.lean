module

public import ConductorDescent.SmallNorm.Fourteen
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.SmallNorm.PuncturePowers
import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.SmallNorm.TwelveRows

/-!
# No zero sum at order twelve

The first row has one label of multiplicity eight and four singletons.
In the companion every occupied label has multiplicity three. The large
agreement count forces a shift order dividing both eight and three.
With only the smaller count the total falls short.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {a b : ℂ} {S : Finset (Fin 7)}

omit [Group G] in
private theorem twelve_first (hk : 0 < k) (ha : a ∈ roots k) (eq : a ^ 35 = b ^ 35)
    (form : rowBag A = cycleBag 5 a + cycleBag 7 b) :
    powerCount 7 (b ^ 7) (rowBag A) = 8 ∧
      ∀ z : ℂ, z ≠ b ^ 7 → powerCount 7 z (rowBag A) ≤ 1 := by
  have count (c : ℂ) : powerCount 7 c (rowBag A) =
      (if c ^ 5 = b ^ 35 then 1 else 0) + (if b ^ 7 = c then 7 else 0) := by
    rw [form, powerCount_add, count_coprime hk ha (by decide : Nat.Prime 5) (by decide),
      count_full (by decide : Nat.Prime 7) (dvd_refl _), ← pow_mul, eq]
  constructor
  · rw [count, ite_eq_left rfl, ite_eq_left (by rw [← pow_mul])]
  intro z ne
  rw [count, ite_eq_right ne.symm]
  split <;> decide

omit [Group G] in
private theorem twelve_second (len : S.card = 3)
    (eq : rowBag B = punctures 5 (seventhBag S)) :
    ∀ z ∈ rowBag B, powerCount 7 (z ^ 7) (rowBag B) = 3 := by
  intro z hz
  have pos : 0 < powerCount 7 (z ^ 7) (rowBag B) :=
    Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hz)
  rw [eq, count_punctures (seventh_letters (dvd_refl 7) _), seventh_card, len] at pos ⊢
  split
  · rfl
  rename_i absent
  rw [ite_eq_right absent] at pos
  omega

private theorem exclude_twelve (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 12) (pair : (A, B) ∈ legendrePairs k G)
    (first : Two k 5 7 (rowBag A)) (len : S.card = 3)
    (eq : rowBag B = punctures 5 (seventhBag S)) : False := by
  obtain ⟨_, _, a, ha, b, _, form⟩ := first
  obtain ⟨same, counts⟩ := twelve_rows ho least size pair form eq
  obtain ⟨big, single⟩ := twelve_first ho.pos ha same form
  have all := twelve_second len eq
  have cap (t : G) (ne : t ≠ 1) : powerCount 7 1 (rowBag (correctedList A B t)) ≤ 8 := by
    rcases counts t ne with eight | many
    · exact eight.le
    rw [corrected_count] at many
    obtain ⟨upper, fixed⟩ := dominant_label ho.pos (A := A) pair.1 ne single
    have limit := powerCount_le 7 1 (products t B)
    rw [products, card_rowBag, ← products] at limit
    have divisor := fixed (by omega)
    rw [big] at divisor
    have stable := full_matches ho.pos (A := B) pair.2.1 (m := 7) (t := t) (by omega)
    have second := period_label stable (B 1 ^ 7)
    rw [all (B 1) (Multiset.mem_map_of_mem B (Finset.mem_univ_val _))] at second
    exact (ne (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 8 3) divisor second))).elim
  have total := agreements_limit ho.pos (A := A) (B := B) pair.1 pair.2.1 7 cap
  have left := agreements_one_label 7 (b ^ 7) A
  have right := agreements_min (m := 7) (d := 3) (X := rowBag B) (fun z hz => (all z hz).ge)
  rw [card_rowBag] at right
  rw [big] at left
  omega

/-- With least prime five, neither row sum vanishes through order fourteen. -/
theorem five_through_14 (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G ≤ 14)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  obtain ⟨n, first, a, ha, S, len, eq⟩ := through_fourteen ho least size pair zero
  exact exclude_twelve ho least n (phase_second ho.pos pair ha) first len eq

end ConductorDescent.SmallNorm
