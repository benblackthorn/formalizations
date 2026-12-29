module

public import Cyc22PaleyBandSevenSingleIndices
public import Cyc22PaleyBandSevenSingleDecode
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod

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

namespace Count

open Reciprocal

/-- Family of pairs of key sets indexed by frame codes. -/
abbrev Pool := Index → Finset (Keys × Keys)
/-- Containment of all candidate pairs in the prescribed sheets. -/
abbrev Sound (D : Pool) := ∀ i, D i ⊆ sheets i

theorem ordinary_sound : Sound ordinary :=
  fun _ _ h => Finset.mem_union.mpr (.inl h)
theorem extra_sound : Sound extra :=
  fun _ _ h => Finset.mem_union.mpr (.inr h)

theorem sheet_carrier {i : Index} {K N : Keys} (hs : (K,N) ∈ sheets i) :
    Carrier i K N := by
  rw [sheets,Finset.mem_union,ordinary_iff,extra_iff] at hs
  rcases hs with ⟨hk,hn⟩|⟨hi,hk,rfl⟩
  · obtain ⟨h₁,h₂,_⟩ := Board.choices_iff.mp hn
    exact ⟨half_size hk,half_nonzero (half_iff_mem.mp hk),h₁,h₂⟩
  · obtain ⟨s,hs,he⟩ := offsets_iff.mp hk
    rw [(orbit_iff hs).mp he]
    exact gap_carrier hs hi

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence renaming RowParam → Layers
/-- Layer choices paired with two key sets. -/
abbrev Parcel := Layers × Keys × Keys

/-- All layers combined with the pairs in the chosen pool. -/
@[expose] def parcels (D : Pool) (i : Index) : Finset Parcel :=
  Finset.univ ×ˢ D i

theorem parcel_count (D : Pool) (i : Index) :
    (parcels D i).card = 44 * (D i).card := by
  rw [parcels,Finset.card_product,Finset.card_univ]
  have h : Fintype.card Layers = 44 := by
    change Fintype.card (F × Bool × Bool) = 44
    simp only [Fintype.card_prod,Fintype.card_bool,ZMod.card]
  rw [h]

/-- Ordered masks reconstructed from an index and a parcel. -/
@[expose] def render (i : Index) (u : Parcel) :=
  ordered i u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2

/-- Image of the parcel family for a single frame code. -/
@[expose] def issue (D : Pool) (i : Index) := (parcels D i).image (render i)
/-- Union of rendered masks over all frame codes. -/
@[expose] def assembly (D : Pool) := Finset.univ.biUnion (issue D)

theorem parcel_injective {D : Pool} (hd : Sound D) {i j : Index} {u v : Parcel}
    (hu : u ∈ parcels D i) (hv : v ∈ parcels D j) (he : render i u = render j v) :
    i = j ∧ u = v := by
  rcases u with ⟨⟨y,b,c⟩,K,N⟩
  rcases v with ⟨⟨z,d,e⟩,L,P⟩
  have hs : (K,N) ∈ sheets i := hd i (Finset.mem_product.mp hu).2
  have ht : (L,P) ∈ sheets j := hd j (Finset.mem_product.mp hv).2
  change ordered i y b c K N = ordered j z d e L P at he
  obtain ⟨hi,hy,hb,hc,hk,hn⟩ :=
    ordered_unique (sheet_carrier hs) (sheet_carrier ht) he
  exact ⟨hi,by rw [hy,hb,hc,hk,hn]⟩

end Count

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
