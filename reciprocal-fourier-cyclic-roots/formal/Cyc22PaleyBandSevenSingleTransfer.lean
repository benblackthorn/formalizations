module

public import Cyc22PaleyBandSevenSingleCircuit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image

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

variable {q : C22ProjectiveRoot} {X M N K H : Keys} {A B : Signal} {y : F}

theorem channel_circuit (v : ChannelsAt q X {y} M N A B) (hy : y ∈ X)
    (hc : X.card = 6) (hs : (M ∪ N).card = 7) (hd : Disjoint M N) :
    Circuit q (reflectKeys y (Xᶜ)) ((M ∪ N)ᶜ) N := by
  have hb : B y ≠ 0 := one_minor_ne v (by rw [hc,Finset.card_singleton,hs]; decide)
  refine ⟨dephase q A B y,2*B y,mul_ne_zero two_ne_zero hb,?_⟩
  intro k hk
  let L (t : F) := dephase q A B y t * capWave q (t*k)
  have h₁ : (∑ t ∈ M, L t) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    dsimp only [L,dephase]
    rw [v.plus t ht,zero_mul,zero_mul]
  have h₂ : (∑ t ∈ N, L t) = 2*B y*(∑ t ∈ N, capWave q (t*k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    dsimp only [L]
    rw [strip_value v ht]
  have he : (∑ t : F, L t) = 0 := strip_zero v hy hk
  rw [← Finset.sum_add_sum_compl (M ∪ N) L,Finset.sum_union hd,h₁,zero_add,h₂,
    add_comm] at he
  exact he

/-- The old labels are h+d·t. The corresponding frequency is d·k,
not its inverse, and the common phase remains nonzero. -/
theorem normal_circuit {h d : F} (hd : d ≠ 0)
    (v : Circuit q K (H.image (fun t => h+d*t)) (N.image (fun t => h+d*t))) :
    Circuit q (K.image (fun k => d*k)) H N := by
  obtain ⟨w,b,hb,he⟩ := v
  refine ⟨fun t => w (h+d*t),b,hb,?_⟩
  intro k hk
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
  have hi : Function.Injective (fun t : F => h+d*t) :=
    fun _ _ hv => mul_left_cancel₀ hd (add_left_cancel hv)
  have hu := he a ha
  rw [Finset.sum_image hi.injOn,Finset.sum_image hi.injOn] at hu
  apply mul_right_cancel₀ (capWave_ne q (h*a))
  rw [zero_mul,add_mul,mul_assoc b,Finset.sum_mul,Finset.sum_mul]
  have hs (t : F) : capWave q (t*(d*a)) * capWave q (h*a) =
      capWave q ((h+d*t)*a) := by
    rw [← capWave_add,show t*(d*a)+h*a=(h+d*t)*a by ring]
  simp only [mul_assoc,hs]
  exact hu

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
