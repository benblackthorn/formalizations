module

public import Cyc22TwelveSingleSevenLabel
public import Cyc22TwelveSingleSevenBound
public import Cyc22TwelveSingleSevenPhysical

/-! Each signed law yields exactly the two original Fits inequalities; four-point comparison is
  preserved. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open DoubleIndex (Row)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {k : K} {a : ℂ} {s s' : K → ℂ}

theorem four_congr {C : Finset K} (he : ∀ v : K, v ≠ 0 → s v = s' v) :
    Four q C s ↔ Four q C s' := by
  have h : moment q s = moment q s' := by
    funext x
    unfold moment
    exact Finset.sum_congr rfl (fun v hv => by rw [he v (Finset.mem_erase.mp hv).1])
  unfold Four
  rw [h]

theorem layer_bound (r : RowFrame U) (c : Hole V)
    (hs : ∀ v : K, v ≠ 0 → stamp r c v = s v) (hg : GoodSign s k a)
    (e : Fin 2) : (keys V e).card ≤ 6 := by
  rw [← block_size r c e]
  apply same_bound hg (bit e)
  intro v hv
  have h := (column_keys r c e _).mp ((mem_block r c e _).mp hv)
  have he : r.w * (c.z + r.w⁻¹ * v - c.z) = v := by
    rw [add_sub_cancel_left, mul_inv_cancel_left₀ r.unit]
  have hn : v ≠ 0 := by
    intro hz
    apply h.1
    rw [hz,mul_zero,add_zero]
  rw [he] at h
  exact ⟨hn,(hs v hn).symm.trans h.2⟩

theorem admissible (o : Row) (z : K) {C : Finset K} (hc : C.card = 4)
    (hp : Polar s) (hg : GoodSign s k a) (hf : Four q C s) :
    (rowOf o C, colOf o z s) ∈ branch q 7 0 := by
  obtain ⟨r,c,_,_,hr,hs⟩ := built o z hc hp
  obtain ⟨h9,h7,h2⟩ := row_size_guard o hc
  obtain ⟨h10,hd⟩ := hole_guard c
  have h6 : majority (colOf o z s) ≤ 6 := by
    rw [← key_majority]
    exact max_le (layer_bound r c hs hg 0) (layer_bound r c hs hg 1)
  refine physical_iff.mpr ⟨h9,h10,?_,h7,hd,r,c,?_⟩
  · change majority (rowOf o C) + doubles (colOf o z s) ≤ (colOf o z s).card ∧
      doubles (rowOf o C) + majority (colOf o z s) ≤ (colOf o z s).card
    omega
  · rw [hr]
    exact (four_congr hs).mpr hf

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
