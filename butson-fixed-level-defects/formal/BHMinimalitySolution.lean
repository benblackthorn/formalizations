module


public import BHMinimalityStatement
import BHMinimalityFour
import BHMinimalityFamily
import BHMinimalityFourier
import BHMinimalityLevels
import BHMinimalityWitness
import BHMainExceptionalGauge
import BHMinimalityTransport

public section

noncomputable section

namespace BHMinimality

open BHT11Amplify (hadamard)
open BHMain.Exceptional (equal_at_attainable)
open BHPrintedPair.P8 (base)
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [Nonempty I]

private theorem singleton {H : Matrix I I ℂ} (hh : hadamard H)
    (size : Fintype.card I = 1) : EqualRanks H := by
  obtain ⟨a, same⟩ := Fintype.card_eq_one_iff.mp size
  simp only [EqualRanks, cut_rank]
  apply equal_at_attainable (k := 1) (Or.inl rfl) hh
  refine ⟨by decide, fun _ => 1, fun j => conj (H a j), fun _ => by simp, ?_, ?_⟩
  · intro j
    rw [mul_comm]
    simpa using hh.1 a j
  · intro i j
    rw [same i, one_mul, pow_one, hh.1]

private theorem small (low : craigen) (five : haagerup)
    (H : Matrix I I ℂ) (hh : hadamard H) (lt : Fintype.card I < 6) : EqualRanks H := by
  have pos := Fintype.card_pos (α := I)
  have sizes : Fintype.card I = 1 ∨ Fintype.card I = 2 ∨ Fintype.card I = 3 ∨
      Fintype.card I = 4 ∨ Fintype.card I = 5 := by omega
  rcases sizes with size | size | size | size | size
  · exact singleton hh size
  · have : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact transfer hh ((low H hh).1 size) (prime_equal 2)
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact transfer hh ((low H hh).2.1 size) (prime_equal 3)
  · obtain ⟨c, hc, h⟩ := (low H hh).2.2 size
    exact transfer hh h (four_equal c hc)
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact transfer hh (five H hh size) (prime_equal 5)

/-- Order minimality uses the two classified lists. All assertions up to
and including minimality of level eight at order six are unconditional. -/
theorem answer : claim := by
  refine ⟨row_form, four_equal, prime_vanish, length_dvd, lower_levels, opening, level, ?_⟩
  intro low five
  obtain ⟨hh, _, eq⟩ := opening
  refine ⟨fun H h lt => small low five H h lt,
    ⟨by decide, base, hh, by rw [eq]; decide⟩, ?_⟩
  rintro n ⟨pos, H, h, strict⟩
  by_contra! lt
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  have equality := small low five H h (by simpa using lt)
  exact strict.ne' (no_gap equality)

end BHMinimality
end
