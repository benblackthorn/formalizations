module

public import Cyc22PaleyBandSevenSingleAnnihilator
public import Cyc22PaleyBandSevenSingleConsecutive
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- Fourier samples at successive field offsets from a starting frequency. -/
abbrev SequenceAt (q : C22ProjectiveRoot) (A : Signal) (r : F) (n : ℕ) : ℂ :=
  ft q A (r+(n : F))

/-- Order-five recurrence for consecutive Fourier samples. -/
abbrev Follows (a : ℂ) (f : ℕ → ℂ) : Prop :=
  ∀ j : ℕ, f (j+5) = a*f (j+4)+f (j+3)-f (j+2)+(1+a)*f (j+1)+f j

theorem tone_shift (q : C22ProjectiveRoot) (r k : F) (j n : ℕ) :
    capWave q ((r+((j+n : ℕ) : F))*k) =
      capWave q ((r+(j : F))*k) * capWave q k ^ n := by
  rw [Nat.cast_add,← add_assoc,add_mul,capWave_add,tone_pow]

theorem follows_at (q : C22ProjectiveRoot) {K : Keys} {A : Signal}
    (h : Half K) (ha : Within K A) (r : F) :
    Follows (gauss q K) (SequenceAt q A r) := by
  intro j
  simp only [SequenceAt,within_ft q ha,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have he := (gauss_laws q h hk).2
  unfold Annihilates at he
  rw [tone_shift q r k j 5,tone_shift q r k j 4,tone_shift q r k j 3,
    tone_shift q r k j 2,tone_shift q r k j 1,he]
  ring

/-- Interpolate only the first five values. Each later entry must
be justified by the exact recurrence in the same character. -/
theorem interpolate_line (q : C22ProjectiveRoot) {K : Keys}
    (h : Half K) (hk : K.card = 5) (r : F) (f : ℕ → ℂ)
    (hf : ∀ j : ℕ, j < 6 → f (j+5) =
      gauss q K*f (j+4)+f (j+3)-f (j+2)+(1+gauss q K)*f (j+1)+f j) :
    ∃ A : Signal, Within K A ∧ ∀ n : ℕ, n < 11 → SequenceAt q A r n = f n := by
  obtain ⟨A,ha,hv⟩ := five_initial q hk r f
  have step := follows_at q h ha r
  refine ⟨A,ha,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases he : n < 5
    · exact hv n he
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, n = j+5 := ⟨n-5,by omega⟩
    rw [step j,hf j (by omega)]
    rw [ih (j+4) (by omega) (by omega),ih (j+3) (by omega) (by omega),
      ih (j+2) (by omega) (by omega),ih (j+1) (by omega) (by omega),
      ih j (by omega) (by omega)]

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
