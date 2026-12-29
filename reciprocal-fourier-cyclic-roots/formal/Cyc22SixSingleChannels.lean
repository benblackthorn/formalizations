module

public import Cyc22SixSingleRows
public import Cyc22CapPhysical
public import Cyc22CapChannels
public import Cyc22SquarePrimeCut
public import Cyc22SquareFullCounts
import Cyc22PaleyEightFieldRank

/-! Take a rank witness on the original matrix and orient only its two coefficient functions. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {M N P Q : Finset F} {A B : F → ℂ}

theorem row_count (hp : (U,V) ∈ positiveSites q 8 9) : U.card = 8 := by
  rw [positiveSites, Finset.mem_filter] at hp
  exact (mem_shape.mp hp.1).1

private theorem exchange (h : ChannelsAt q M N P Q A B) :
    ChannelsAt q N M P Q B A := by
  refine ⟨h.right, h.left, ?_, ?_, fun h' => h.nontrivial ⟨h'.2,h'.1⟩⟩
  · rw [add_comm B A]
    exact h.plus
  intro v hv
  have hm := h.minus v hv
  rw [ft_wave] at hm ⊢
  calc
    _ = -(∑ r : F, (A-B) r * capWave q (v*r)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Pi.sub_apply]
      ring
    _ = 0 := by rw [hm, neg_zero]

theorem oriented_channels (hp : (U,V) ∈ positiveSites q 8 9) (α : Fin 2) :
    ∃ A B, ChannelsAt q (keys U α) (keys U (opposite α)) (keys V 0) (keys V 1) A B := by
  have hr : (c22OrderedFourierMinor q U V).rank < U.card := by
    rw [EightField.nine_rank hp, row_count hp]
    decide
  obtain ⟨A,B,h⟩ := physical_channels hr
  fin_cases α
  · exact ⟨A,B,h⟩
  exact ⟨B,A,exchange h⟩

theorem column_equation (h : ChannelsAt q M N (keys V 0) (keys V 1) A B)
    {j : Fin 22} (hj : j ∈ V) :
    ft q A (c22ActualSiteResidue j) +
      (-1 : ℂ)^(c22ActualSiteParity j).val * ft q B (c22ActualSiteResidue j) = 0 := by
  have hv : c22ActualSiteResidue j ∈ keys V (c22ActualSiteParity j) := by
    rw [mem_keys, site_key]
    exact hj
  generalize c22ActualSiteParity j = s at hv ⊢
  fin_cases s
  · have h₀ := h.plus _ hv
    simpa [ft_wave, add_mul, Finset.sum_add_distrib] using h₀
  have h₁ := h.minus _ hv
  simpa [ft_wave, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_add_neg,
    add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib] using h₁

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
