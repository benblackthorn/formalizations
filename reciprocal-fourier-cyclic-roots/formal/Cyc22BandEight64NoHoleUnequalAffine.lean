module

public import Cyc22BandEight64NoHoleRowMount

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Odd column sum minus the even column sum. -/
@[expose] def sumGap (V : Shore) : K :=
  (∑ y ∈ keys V 1,y) - ∑ y ∈ keys V 0,y

theorem mount_sum (z s : K) (hs : s ≠ 0) (S : Finset K) (four : S.card = 4) :
    (∑ y ∈ mount z s S,y) = 4*z + s*(∑ y ∈ S,y) := by
  have inj : Function.Injective (fun y : K => z+s*y) :=
    fun _ _ h => mul_left_cancel₀ hs (add_left_cancel h)
  rw [mount,Finset.sum_image inj.injOn,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,four,Nat.cast_ofNat,Finset.mul_sum]

theorem recover_half {S : Finset K} (e : Fin 4 ≃ ↥S)
    (f : Fin 4 → K) (z s : K) (eq : ∀ i, (e i).val = z+s*f i) :
    S = mount z s (Finset.univ.image f) := by
  ext y
  rw [mount,Finset.mem_image]
  constructor
  · intro hy
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    exact ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,by rw [← eq,hi]⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [← eq]
    exact (e i).property

namespace Orders

variable {U V : Shore} {a : Fin 2}

theorem center_sum (L : Orders U V a) : 4*L.center = ∑ y ∈ keys V 0,y := by
  rw [center,mul_div_cancel₀ _ (by decide : (4 : K) ≠ 0),
    Fintype.sum_equiv L.P (fun i => (L.P i).val) (fun j => j.val) (fun _ => rfl),
    Finset.sum_coe_sort (keys V 0) (fun y => y)]

end Orders

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
