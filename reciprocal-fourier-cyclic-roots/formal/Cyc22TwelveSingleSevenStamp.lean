module

public import Cyc22TwelveSingleSevenDirection
public import Cyc22TwelveSingleSevenPhysical
public import Cyc22TwelveCharacter

/-! Read both polynomial signs back as the actual complex parity stamp away from the single
  possible zero. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Polynomial

variable {q : C22ProjectiveRoot} {U V : Shore} {r : RowFrame U} {c : Hole V}
    {A B : Polynomial K} {k e v : K}

theorem original_pencil (h : (U,V) ∈ branch q 7 0) (r : RowFrame U) (c : Hole V) :
    ∃ A B : Polynomial K, Pencil (block r c 0) (block r c 1) A B := by
  obtain ⟨⟨A,B,hA,hB,hn,hM,hN⟩,hs,h₀,h₁⟩ := actual_blocks h r c
  exact ⟨A,B,by omega,by omega,(punctured r c).2,hA,hB,hn,hM,hN⟩

theorem polar (r : RowFrame U) (c : Hole V) (x : K) :
    stamp r c x = 1 ∨ stamp r c x = -1 := by
  unfold stamp
  split <;> simp

theorem outer_sign (he : e = 1 ∨ e = -1) : -(up e) = 1 ∨ -(up e) = -1 := by
  have hm : (-1 : K) ≠ 1 := by decide
  rcases he with rfl|rfl <;> simp [up,hm]

theorem read_sign (h : Pencil (block r c 0) (block r c 1) A B)
    (he : e = 1 ∨ e = -1) (hf : A = C e * ((X + C k)^5 * B))
    (hv : v ≠ 0) (hb : B.eval v ≠ 0) : stamp r c v = -(up e) * chi (v+k) := by
  have hm : (-1 : K) ≠ 1 := by decide
  rcases direction h he hf hv hb with ⟨hi,hp⟩|⟨hi,hp⟩
  · rw [stamp, ite_eq_left ((mem_block r c 0 _).mp hi), chi, hp]
    rcases he with rfl|rfl <;> simp [up,hm]
  · have hn : v ∉ block r c 0 := fun hv' => Finset.disjoint_left.mp (punctured r c).1 hv' hi
    rw [stamp, ite_eq_right (mt (mem_block r c 0 _).mpr hn), chi, hp]
    rcases he with rfl|rfl <;> simp [up,hm]

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
