module

public import Cyc22DigitsLabelCentralFlatJetOmit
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

variable {q : C22ProjectiveRoot} {t y : Labels} {A B : Signal} {N : Keys} {u v : F}

theorem majority_eight (ht : Clean t) : ((Sites t)ᶜ).card = 8 := by
  rw [Finset.card_compl,ZMod.card,three_keys ht]

theorem whole_incidence (ht : Clean t) (hy : Clean y)
    (w : ChannelsAt q (Sites t)ᶜ (Sites y) Nᶜ N A B) :
    br (mixed q N y t 0) (mixed q N y t 1) (mixed q N y t 2) = 0 := by
  have hc : 8 ≤ (Nᶜ ∪ N).card := by
    have hu : Nᶜ ∪ N = (Finset.univ : Keys) := by
      ext i
      rw [Finset.mem_union,Finset.mem_compl]
      exact iff_of_true (or_comm.mp (Classical.em _)) (Finset.mem_univ i)
    rw [hu,Finset.card_univ,ZMod.card]
    decide
  have hn := minority_ne w (majority_eight ht) hc hy
  have he (i : Fin 3) : act (mixed q N y t i) (weightsAt B y) = 0 := by
    exact (omitted w.left w.right hy (whole_transform w) i).trans (mul_zero _)
  exact three_zero hn (he 0) (he 1) (he 2)

theorem border_incidence (ht : Clean t) (hy : Clean y) (m : Marks u v N)
    (w : ChannelsAt q (Sites t)ᶜ (Sites y) (bright v N) (dark u N) A B) :
    border (wave q y u) (wave q (-t) v)
      (mixed q N y t 0) (mixed q N y t 1) (mixed q N y t 2) = 0 := by
  have hc : 8 ≤ (bright v N ∪ dark u N).card := by rw [mark_cover m]; decide
  have hn := minority_ne w (majority_eight ht) hc hy
  have hr : act (wave q y u) (weightsAt B y) = 0 := by
    have hp := w.plus u (Finset.mem_compl.mpr (fun e =>
      (Finset.mem_insert.mp e).elim m.apart m.un))
    have hm := w.minus u (Finset.mem_insert_self _ _)
    rw [ft_add,Pi.add_apply] at hp
    rw [ft_sub,Pi.sub_apply] at hm
    exact (triple_ft q hy w.right u).trans (split_zero hp hm).2
  have he := omitted w.left w.right hy (border_transform w)
  exact border_zero (h := wave q (-t) v) hn (capWave_ne q (v*((-t) 0)))
    hr (he 0) (he 1) (he 2)

/-- Exact physical left determinant. The same x,y,z label the
two factors, with **minus** on the omission side. -/
theorem whole_exterior (ht : Clean t) (hy : Clean y)
    (w : ChannelsAt q (Sites t)ᶜ (Sites y) Nᶜ N A B) :
    (∑ a, ∑ b, ∑ c, dye N a*dye N b*dye N c *
      (br (wave q y a) (wave q y b) (wave q y c) *
       br (wave q (-t) a) (wave q (-t) b) (wave q (-t) c))) = 0 := by
  rw [full_product]
  exact (congrArg ((6 : ℂ) * ·) (whole_incidence ht hy w)).trans (mul_zero _)

/-- One repeated key is u on the minority side. The free
omission correction has key v, not u. -/
theorem border_exterior (ht : Clean t) (hy : Clean y) (m : Marks u v N)
    (w : ChannelsAt q (Sites t)ᶜ (Sites y) (bright v N) (dark u N) A B) :
    (∑ a, ∑ b, dye N a*dye N b *
      (br (wave q y u) (wave q y a) (wave q y b) *
       br (wave q (-t) v) (wave q (-t) a) (wave q (-t) b))) = 0 := by
  rw [double_product]
  exact (congrArg ((2 : ℂ) * ·) (border_incidence ht hy m w)).trans (mul_zero _)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
