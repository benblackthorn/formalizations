module

public import Cyc22PaleyBandSixCubicLevels
public import Cyc22PaleyBandSixCubicPositive
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Cubic

/-- Ordered pairs of distinct triples with a common mean. -/
@[expose] def ordered (k : F) : Finset (Keys × Keys) :=
  (level k ×ˢ level k) \ (level k).image (fun P => (P,P))

theorem ordered_mem {P N : Keys} {k : F} :
    (P,N) ∈ ordered k ↔ tripleAt k P ∧ tripleAt k N ∧ P ≠ N := by
  rw [ordered,Finset.mem_sdiff,Finset.mem_product,level_mem,level_mem,Finset.mem_image]
  constructor
  · rintro ⟨⟨hp,hn⟩,he⟩
    refine ⟨hp,hn,?_⟩
    intro e
    subst N
    exact he ⟨P,level_mem.mpr hp,rfl⟩
  · rintro ⟨hp,hn,h⟩
    refine ⟨⟨hp,hn⟩,?_⟩
    rintro ⟨Q,_,he⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact h (h₁.symm.trans h₂)

theorem ordered_size (k : F) : (ordered k).card = 210 := by
  have hd : (level k).image (fun P => (P,P)) ⊆ level k ×ˢ level k := by
    intro p hp
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hs,hs⟩
  have hi : Function.Injective (fun P : Keys => (P,P)) := by
    intro p q h
    exact (Prod.mk.inj h).1
  rw [ordered,Finset.card_sdiff_of_subset hd,Finset.card_product,
    Finset.card_image_of_injective _ hi,fifteen]

/-- Column mask packing the two ordered triples. -/
@[expose] def make (t : Keys × Keys) := pack t.1 t.2

theorem make_inj : Function.Injective make := by
  rintro ⟨P,N⟩ ⟨X,Y⟩ h
  change pack P N = pack X Y at h
  have a := congrArg (fun V => keys V 0) h
  have b := congrArg (fun V => keys V 1) h
  rw [pack_even,pack_even] at a
  rw [pack_odd,pack_odd] at b
  exact Prod.ext a b

/-- Column masks obtained from distinct triples at the given mean. -/
@[expose] def atMean (k : F) := (ordered k).image make
/-- Union of cubic column masks over all means. -/
@[expose] def columns := Finset.univ.biUnion atMean

theorem pack_at {k : F} {P N : Keys} :
    pack P N ∈ atMean k ↔ tripleAt k P ∧ tripleAt k N ∧ P ≠ N := by
  change make (P,N) ∈ (ordered k).image make ↔ _
  rw [Finset.mem_image,← ordered_mem]
  constructor
  · rintro ⟨t,ht,he⟩
    exact (make_inj he) ▸ ht
  · exact fun h => ⟨_,h,rfl⟩

end Cubic

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
