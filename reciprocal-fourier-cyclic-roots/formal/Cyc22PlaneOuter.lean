module

public import Cyc22PlaneOmissions
import Cyc22PaleyEightNoSpareDisjoint
import Cyc22CenteredFreeFrequencies
import Cyc22CenteredPrice
import Cyc22CapWave

/-! The true opposite-sign value costs half an odd two-frequency determinant. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open EvenCenter.Upper

theorem short_value {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
    (g : ChannelsAt q X Y C D A B) {x : F} (hx : x ∈ D) :
    ft q (A + B) x = 2 * ft q B x := by
  have he : 2 * ft q B x = ft q (A + B) x - ft q (A - B) x := by
    simp only [ft_wave, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [Pi.add_apply, Pi.sub_apply]
    ring
  rw [g.minus x hx, sub_zero] at he
  exact he.symm

theorem exclude_eight {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
    (g : ChannelsAt q X Y C D A B) (dx : Disjoint X Y)
    (nc : Disjoint C D) (xh : X.card = 6) (yh : Y.card = 3)
    (cc : C.card = 8) (dd : D.card = 2) : False := by
  have hs : (X ∪ Y).card = 9 := by
    rw [Finset.card_union_of_disjoint dx, xh, yh]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have nx : x ∉ C := fun h => Finset.disjoint_left.mp nc h hx
  obtain ⟨u, v, xu, xv, uv, span⟩ := three_slots cc nx g.plus
  obtain ⟨a, b, ab, na, nb, _⟩ := missing_pair hs
  obtain ⟨h, _, eq, _⟩ := EightField.NoSpare.plus_row g dx
  have ha : (A + B) a = 0 := by
    by_contra e
    exact na (h a e)
  have hb : (A + B) b = 0 := by
    by_contra e
    exact nb (h b e)
  apply impossible_price q ab uv (retained g dx hs cc nx) (short_value g hx)
  exact EightField.NoSpare.small_cost g.right eq (three_cost q (A + B) xu xv uv span ha hb)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
