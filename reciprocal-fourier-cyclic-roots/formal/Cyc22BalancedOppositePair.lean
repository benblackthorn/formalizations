module

public import Cyc22BalancedCommonCubic
public import Cyc22BalancedCenteredOrbit

/-!
# The actual even triple determines the orientation of the recovered scale
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open SevenOne.Balanced

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming tenth_power → tenth

private theorem oppose {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) (h : x^2 = -k^2) :
    False := by
  have e : x^10 = -(k^10) := by
    calc
      _ = (x^2)^5 := by ring
      _ = _ := by rw [h]; ring
  rw [tenth hx,tenth hk] at e
  exact (by decide : (1:F) ≠ -1) e

private theorem central_impossible {X Y : Finset F} (hx : X.card = 3) (hy : Y.card = 3)
    (dis : Disjoint X Y) (p : Cubic X) (q : Cubic Y)
    (hr : p.r = q.r) (ha : p.a = q.a) : p.r ∉ X := by
  intro he
  have hn : q.r ∉ Y := fun hh => Finset.disjoint_left.mp dis he (by rw [hr]; exact hh)
  obtain ⟨k,hk,_,hs⟩ := q.noncentral hy hn
  have hb : p.b = 0 := by
    have e := p.root _ he
    simpa only [sub_self,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,zero_add] using e.symm
  obtain ⟨x,hh⟩ := Finset.card_pos.mp (show 0 < (X.erase p.r).card by
    rw [Finset.card_erase_of_mem he,hx]
    decide)
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hh
  have hz : ((x-p.r)^2+k^2)*(x-p.r) = 0 := by
    calc
      _ = (x-p.r)^3 + p.a*(x-p.r) := by rw [ha,hs]; ring
      _ = 0 := (p.root x hm).trans hb
  have e := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne)
  have heq : (x-p.r)^2 = -k^2 := add_right_cancel (e.trans (neg_add_cancel (k^2)).symm)
  exact oppose (sub_ne_zero.mpr hne) hk heq

theorem pair_shape {P : Panel} {h : Tab} (s : Lift P.cut h) :
    ∃ r k : F, k ≠ 0 ∧ P.X = band r k tri ∧ P.Y = band r (-k) tri := by
  obtain ⟨p⟩ := cubic_exists P.X P.nx
  obtain ⟨q⟩ := cubic_exists P.Y P.ny
  obtain ⟨hr,ha⟩ := common_cubic s p q
  have ex := central_impossible P.nx P.ny P.sep p q hr ha
  have ey := central_impossible P.ny P.nx P.sep.symm q p hr.symm ha.symm
  obtain ⟨k,hk,hx,hs⟩ := p.noncentral P.nx ex
  obtain ⟨l,_,hy,ht⟩ := q.noncentral P.ny ey
  have hn : l ≠ k := by
    intro e
    have eq : P.Y = P.X := by rw [hy,hx,hr,e]
    have hm : P.X.Nonempty := Finset.card_pos.mp (by rw [P.nx]; decide)
    obtain ⟨x,hx⟩ := hm
    exact Finset.disjoint_left.mp P.sep hx (by rw [eq]; exact hx)
  have hz : (l-k)*(l+k) = 0 := by
    calc
      _ = l^2-k^2 := by ring
      _ = _ := by rw [← ht,← hs,ha,sub_self]
  have hl : l = -k := add_right_cancel
    (((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)).trans (neg_add_cancel k).symm)
  exact ⟨p.r,k,hk,hx,by rw [hy,hr,hl]⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
