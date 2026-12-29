module

public import Cyc22DigitsLabelCentralFlatJetLoud
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {h t : F} {M : Signal} {τ : ℂ}

/-- The missing key h supplies two live outputs. The doubled
key t supplies neither. Every other one supplies exactly one,
with its actual sign. Sets, not just the final cardinal sum. -/
theorem impulse_frequencies (q : C22ProjectiveRoot) (hne : h ≠ t)
    (hp : τ + M h ≠ 0) (hm : τ - M h ≠ 0) (ht : M t = 0)
    (hl : ∀ x : F, x ≠ h → x ≠ t → M x ≠ 0) :
    live (ft q (synth q (impulse h t τ M) + synth q M)) = dark h (cutSet h t) ∧
    live (ft q (synth q (impulse h t τ M) - synth q M)) = (fullSet h t)ᶜ := by
  have h11 : (11 : ℂ) ≠ 0 := by norm_num
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  constructor
  · ext x
    rw [live_mem,ft_add,Pi.add_apply,ft_synth,ft_synth,← mul_add,dark,Finset.mem_insert]
    by_cases he : x = h
    · subst x
      rw [impulse_here]
      exact iff_of_true (mul_ne_zero h11 hp) (.inl rfl)
    rw [or_iff_right he,cutSet,Finset.mem_erase]
    by_cases hn : x ∈ fullSet h t
    · rw [impulse_neg τ M hn,← two_mul,and_iff_left hn]
      by_cases hg : x = t
      · subst x
        simp [ht]
      exact iff_of_true (mul_ne_zero h11 (mul_ne_zero h2 (hl x he hg))) hg
    rw [impulse_pos τ M hn he,neg_add_cancel]
    simp [hn]
  · ext x
    rw [live_mem,ft_sub,Pi.sub_apply,ft_synth,ft_synth,← mul_sub,Finset.mem_compl]
    by_cases he : x = h
    · subst x
      rw [impulse_here]
      exact iff_of_true (mul_ne_zero h11 hm) (cut_center h t)
    by_cases hn : x ∈ fullSet h t
    · rw [impulse_neg τ M hn,sub_self]
      simp [hn]
    have hg : x ≠ t := fun e => hn (e.symm ▸ cut_mark hne)
    rw [impulse_pos τ M hn he,show -M x - M x = -(2*M x) by ring]
    exact iff_of_true (mul_ne_zero h11 (neg_ne_zero.mpr (mul_ne_zero h2 (hl x he hg)))) hn

variable {y : Labels} {T : Keys} {r s : F}

theorem hole_second (q : C22ProjectiveRoot)
    (hne : h ≠ t) (hy : Clean y) (ht : T.card = 3)
    (hn : ray y r s ≠ 0) (he : T ⊆ chord y r s) (hs : RowSafe y r s) :
    (channelBin q (holeA q h t (holeTerm q h t y r s) y (holeWord q h t y r s))
      (plainB q h y (holeWord q h t y r s))).2 = 0 := by
  have H := impulse_frequencies q (M := train q h y (holeWord q h t y r s))
    (τ := holeTerm q h t y r s) hne
    (by rw [train_center]; exact hole_plus q hne hy ht hn he)
    (by rw [train_center]; exact hole_minus q hne hy ht hn he)
    (hole_solution q hne hy hn he).twin
    (fun _ hh hx => singleton_loud q hy hne hh hx hs hn)
  have hh := (cut_band hne).toMarks.un
  unfold channelBin holeA plainB
  simp only [H.1,H.2,dark,Finset.card_insert_of_notMem hh,cut_card hne,Finset.card_compl,
    fullSet,palette_size,ZMod.card]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
