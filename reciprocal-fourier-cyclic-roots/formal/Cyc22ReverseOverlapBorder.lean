module

public import Cyc22ReverseOverlapSigned

/-! The exact same-q border, with all actual coordinates and the nonzero signal still present. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

/-- No relation between the short frequency set D and the four free positions Cᶜ is presumed. -/
structure Border (q : C22ProjectiveRoot) (R S C D : Keys) (P a : Signal) (b : ℂ) : Prop where
  live : P ≠ 0
  values : a = amplitudes q P
  away : Zeros C a
  holes : Zeros (R ∪ S)ᶜ P
  inverse : ∀ x, P x = ∑ e ∈ Cᶜ, a e * phase q (-(x * e))
  signed : ∀ t ∈ D, (∑ x ∈ S.erase 0, P x * phase q (x * t)) - (11 : ℂ) / 2 * a t = -b

variable {q : C22ProjectiveRoot} {R S C D : Keys} {P a : Signal} {b : ℂ}

theorem Chart.border (c : Chart R S C D) {A B : Signal} (g : ChannelsAt q R S C D A B) :
    Border q R S C D (A + B) (amplitudes q (A + B)) (B 0) :=
  ⟨c.merged_ne g, rfl, free_only g.plus, missing_rows g, inverse_free g.plus,
    fun _ ht => c.signed g ht⟩

theorem Border.difference (z : Border q R S C D P a b) {t u : F}
    (tD : t ∈ D) (uD : u ∈ D) :
    2 * (∑ x ∈ S.erase 0, P x * (phase q (x * t) - phase q (x * u))) =
      11 * (a t - a u) := by
  have e := (z.signed t tD).trans (z.signed u uD).symm
  simp only [mul_sub, Finset.sum_sub_distrib]
  calc
    _ = 2 * (((∑ x ∈ S.erase 0, P x * phase q (x * t)) - (11 : ℂ) / 2 * a t) -
        ((∑ x ∈ S.erase 0, P x * phase q (x * u)) - (11 : ℂ) / 2 * a u)) +
          (11 * a t - 11 * a u) := by ring
    _ = _ := by rw [e, sub_self, mul_zero, zero_add]

theorem physical_border {U V : Shore}
    (hp : (U, V) ∈ ((other q).filter fun p => ¬ 6 < majority p.1)) (hu : doubles U = 1) :
    ∃ R S C D : Keys, Chart R S C D ∧
      ∃ A B : Signal, ChannelsAt q R S C D A B ∧
        Border q R S C D (A + B) (amplitudes q (A + B)) (B 0) := by
  obtain ⟨R, S, C, D, y, A, B, _, _, c, g⟩ := enter hp hu
  exact ⟨_, _, _, _, c, _, _, g, c.border g⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
