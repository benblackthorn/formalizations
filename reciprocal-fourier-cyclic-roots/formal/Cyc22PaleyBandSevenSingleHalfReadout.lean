module

public import Cyc22PaleyBandSevenSingleLines
import Mathlib.Data.ZMod.Basic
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

/-- Pair of coefficients read at the origin-adjusted frame position. -/
@[expose] def letter (t : Parity.Kind) (x : F) : Letter :=
  tape t (x-origin t).val

theorem letter_slot (t : Parity.Kind) {n : ℕ} (hn : n < 11) :
    letter t (halfSlot t n) = tape t n := by
  rw [letter,halfSlot,add_sub_cancel_left,digit_val hn]

/-- Zero totals for the two integer coordinates over the selected keys. -/
abbrev Pays (t : Parity.Kind) (N : Keys) : Prop :=
  (∑ x ∈ N, (letter t x).1) = 0 ∧ (∑ x ∈ N, (letter t x).2) = 0

theorem speak_sum (t : Parity.Kind) {a : ℂ} (h : Quadratic a) (N : Keys) :
    (∑ x ∈ N, speak a (letter t x)) = 0 ↔ Pays t N := by
  simp only [speak,Finset.sum_add_distrib,← Finset.sum_mul]
  have hc (f : F → ℤ) : (∑ x ∈ N, (f x : ℂ)) = ((∑ x ∈ N, f x : ℤ) : ℂ) :=
    (map_sum (Int.castRingHom ℂ) f N).symm
  rw [hc (fun x => (letter t x).1),hc (fun x => (letter t x).2),split_coeff h]

theorem line_on_keys (q : C22ProjectiveRoot) {K : Keys} (h : Half K)
    (hk : K.card = 5) (t : Parity.Kind) :
    ∃ A : Signal, Within K A ∧ A ≠ 0 ∧ Zeros (panel t).points (ft q A) ∧
      ∀ x : F, ft q A x = speak (gauss q K) (letter t x) := by
  obtain ⟨A,ha,hv⟩ := line_lives q h hk (origin t) (certifies t)
  have read (x : F) : ft q A x = speak (gauss q K) (letter t x) := by
    have he := hv (x-origin t).val (ZMod.val_lt _)
    rw [SequenceAt,ZMod.natCast_zmod_val,
      show origin t + (x-origin t) = x by ring] at he
    exact he
  refine ⟨A,ha,?_,?_,read⟩
  · obtain ⟨j,hj,hn⟩ := present_read t (gauss q K)
    apply live_read (q := q) (t := halfSlot t j)
    rw [read,letter_slot t (by omega)]
    exact hn
  · intro x hx
    obtain ⟨n,hn,rfl⟩ := (blank_iff t x).mp hx
    obtain ⟨hs,hz⟩ := blank_read t (gauss q K) hn
    rw [read,letter_slot t hs]
    exact hz

/-- These two integer zeros are necessary and sufficient at the
original q for either of the two halves. No hypothesis on N. -/
theorem half_iff (q : C22ProjectiveRoot) {K : Keys} (h : Half K)
    (hk : K.card = 5) (t : Parity.Kind) (N : Keys) :
    Circuit q K (panel t).points N ↔ Pays t N := by
  obtain ⟨A,ha,hn,hz,he⟩ := line_on_keys q h hk t
  obtain ⟨k,hk'⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
  have hc : K.card = (panel t).points.card+1 := by rw [hk,(panel t).card]
  rw [circuit_iff hc ha hz hn]
  simp only [he]
  exact speak_sum t (gauss_laws q h hk').1 N

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
