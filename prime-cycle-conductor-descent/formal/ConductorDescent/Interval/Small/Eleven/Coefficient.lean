module

public import ConductorDescent.Interval.Small.Eleven.Singleton
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.PrimeInventory

/-!
# A projected lag has at most one surviving coefficient
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


theorem eleven (ho : Odd k) (legal : AllLetters k X) (zero : X.sum = 0)
    (size : X.card = 24) (marks : 2 ≤ X.count 1) : OneCoefficient k 11 X := by
  have pp : Nat.Prime 11 := by decide
  induction k using Nat.strong_induction_on generalizing X with
  | ind k ih =>
    by_cases dv : 11 ∣ k
    swap
    · have van := equal_powers ho.pos legal (Y := 0) (by simp [AllLetters])
        (by simpa using zero) (pp.coprime_iff_not_dvd.mpr dv)
      exact .inl (by simpa using van)
    obtain ⟨m,rfl⟩ := dv
    have mo := ho.of_dvd_nat (Nat.dvd_mul_left m 11)
    by_cases rep : 11 ∣ m
    swap
    · exact reduced mo (pp.coprime_iff_not_dvd.mpr rep) legal zero size marks
    obtain ⟨Y,Z,eq,lower,van,none⟩ := ProjectionSize.big_column mo.pos pp rep legal zero
    by_cases nil : Z = 0
    · rw [nil,add_zero] at eq
      subst X
      exact (ih m (by have := mo.pos; omega) mo lower van size marks).lift (dvd_mul_left m 11)
    have left := Multiset.count_le_card 1 Y
    have right := Multiset.card_pos.mpr nil
    rw [eq,Multiset.card_add] at size
    rw [eq,Multiset.sum_add,van,zero_add] at zero
    have rest : AllLetters (11*m) Z :=
      fun z hz => legal z (by rw [eq]; exact Multiset.mem_add.mpr (.inr hz))
    have l := prime_projection mo pp (by decide) lower van (by omega)
    have r := prime_projection ho pp (by decide) rest zero (by omega)
    have yl : 0 < Y.card := by
      have hz : 1 ∉ Z := by
        intro hit
        have pos : 0 < powerCount 11 1 Z := Multiset.count_pos.mpr
          (Multiset.mem_map.mpr ⟨1,hit,one_pow _⟩)
        omega
      rw [eq,Multiset.count_add,Multiset.count_eq_zero.mpr hz] at marks
      omega
    have := l.gap
    have := r.gap
    have u : OneCoefficient (11*m) 11 Y :=
      (strict_projection mo pp (by decide) lower van (by omega)).lift (dvd_mul_left m 11)
    have v := strict_projection ho pp (by decide) rest zero (by omega)
    unfold OneCoefficient at u v ⊢
    rw [eq,Multiset.map_add,Multiset.sum_add]
    by_cases y : (Y.map (· ^ 11)).sum = 0
    · rwa [y,zero_add]
    by_cases z : (Z.map (· ^ 11)).sum = 0
    · rwa [z,add_zero]
    have := l.start y
    have := r.start z
    omega

variable [Group G]

theorem coefficient (ho : Odd k) (qp : q.Prime) (large : 11 ≤ q)
    (size : Fintype.card G = 11) (pair : (A,B) ∈ legendrePairs k G) (nt : t ≠ 1) :
    OneCoefficient k q (rowBag (correctedList A B t)) := by
  have row := corrected_row (P := (A,B)) pair.1 pair.2.1 t
  have legal := letters_rowBag _ row
  have zero := corrected_zero pair nt
  have len : (rowBag (correctedList A B t)).card = 24 := by rw [corrected_length,size]
  by_cases eq : q = 11
  · subst q
    apply eleven ho legal zero len
    have two : 2 ≤ powerCount 1 1 (rowBag (correctedList A B t)) := by rw [corrected_count]; omega
    simpa [powerCount] using two
  have odd := qp.odd_of_ne_two (by omega)
  obtain ⟨i,hi⟩ := odd
  exact strict_projection ho qp (by omega) legal zero (by omega)

end ConductorDescent.Interval.Small.ElevenSites
