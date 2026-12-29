module

public import Cyc22DigitsLabelCentralFlatJetReciprocity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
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

/-- Integer cost assigned to each pair of bin counts. -/
abbrev Tariff := ℕ × ℕ → ℤ
/-- Orientation, column mask and two sets of row keys. -/
abbrev LedgerEntry := Bool × Shore × Keys × Keys

/-- All ledger entries from the column family and two triples. -/
abbrev ledger (B : Finset Shore) : Finset LedgerEntry :=
  (Finset.univ : Finset Bool) ×ˢ (B ×ˢ (trays ×ˢ trays))

/-- Pair of masks read from the row orientation and column entry. -/
abbrev readOrder (a : LedgerEntry) : Masks := (pairedRow a.1 a.2.2.2 a.2.2.1,a.2.1)

/-- Sector-two masks whose column lies in the prescribed set. -/
abbrev restrictTwo (q : C22ProjectiveRoot) (B : Finset Shore) : Finset Masks :=
  (sectorMasks q 2).filter fun m => m.2 ∈ B

/-- No presumed rank for the ambient book. -/
@[expose] def entry (q : C22ProjectiveRoot) (f : Tariff) (w : ℤ)
    (b : Bool) (V : Shore) (Y T : Keys) : ℤ :=
  if (pairedRow b T Y,V) ∈ sectorMasks q 2 then
    taggedPrice q f w (pairedRow b T Y,V) else 0

/-- Sum of ledger contributions over the second triple. -/
abbrev charges (q : C22ProjectiveRoot) (f : Tariff) (w : ℤ) (b : Bool) (V : Shore)
    (Y : Keys) := ∑ T ∈ trays, entry q f w b V Y T

variable {B : Finset Shore}

theorem ledger_mem {b : Bool} {V : Shore} {Y T : Keys} :
    (b,V,Y,T) ∈ ledger B ↔ V ∈ B ∧ Y.card = 3 ∧ T.card = 3 := by
  simp only [ledger,Finset.mem_product,Finset.mem_univ,true_and,trays_mem]

theorem read_order_inj (B : Finset Shore) : Set.InjOn readOrder ↑(ledger B) := by
  rintro ⟨b,V,Y,T⟩ ha ⟨d,W,Z,S⟩ hc he
  obtain ⟨_,hy,ht⟩ := ledger_mem.mp ha
  obtain ⟨_,hz,hs⟩ := ledger_mem.mp hc
  have hu : pairedRow b T Y = pairedRow d S Z := congrArg Prod.fst he
  have hv : V = W := congrArg Prod.snd he
  have h₁ : Y.card < (Tᶜ).card := by rw [hy,Finset.card_compl,ZMod.card,ht]; decide
  have h₂ : Z.card < (Sᶜ).card := by rw [hz,Finset.card_compl,ZMod.card,hs]; decide
  obtain ⟨hd,heq,hyz⟩ := place_unique (d := b) (e := d) h₁ h₂ hu
  have hh : T = S := by rw [← compl_compl T,heq,compl_compl]
  exact Prod.ext hd (Prod.ext hv (Prod.ext hyz hh))

theorem ledger_exact (q : C22ProjectiveRoot) (B : Finset Shore) :
    ((ledger B).image readOrder).filter (fun m => m ∈ sectorMasks q 2) = restrictTwo q B := by
  apply Finset.ext
  rintro ⟨U,V⟩
  rw [Finset.mem_filter,restrictTwo,Finset.mem_filter]
  constructor
  · rintro ⟨ha,hm⟩
    obtain ⟨⟨b,W,Y,T⟩,hw,he⟩ := Finset.mem_image.mp ha
    have heq : W = V := congrArg Prod.snd he
    exact ⟨hm,heq ▸ (ledger_mem.mp hw).1⟩
  · rintro ⟨hm,hV⟩
    obtain ⟨b,_,y,t,hy,ht,hu,_⟩ := sector_two_data hm
    exact ⟨Finset.mem_image.mpr ⟨(b,V,Sites y,Sites t),
      ledger_mem.mpr ⟨hV,three_keys hy,three_keys ht⟩,Prod.ext hu rfl⟩,hm⟩

theorem ledger_read (q : C22ProjectiveRoot) (B : Finset Shore) (f : Tariff) (w : ℤ) :
    (∑ m ∈ restrictTwo q B, taggedPrice q f w m) =
      ∑ b : Bool, ∑ V ∈ B, ∑ Y ∈ trays, charges q f w b V Y := by
  rw [← ledger_exact,Finset.sum_filter,Finset.sum_image (read_order_inj B)]
  simp only [ledger,Finset.sum_product,readOrder,charges,entry]

theorem ledger_total (q : C22ProjectiveRoot) (B : Finset Shore) (f : Tariff)
    (w L : ℤ) (hs : ∀ b, ∀ V ∈ B, (∑ Y ∈ trays, charges q f w b V Y) = L) :
    (∑ m ∈ restrictTwo q B, taggedPrice q f w m) = 2 * (B.card : ℤ) * L := by
  rw [ledger_read]
  have hh (b : Bool) :
      (∑ V ∈ B, ∑ Y ∈ trays, charges q f w b V Y) = (B.card : ℤ) * L := by
    rw [Finset.sum_congr rfl (hs b),Finset.sum_const,nsmul_eq_mul]
  have hb : Fintype.card Bool = 2 := by decide
  simp only [hh,Finset.sum_const,Finset.card_univ,hb,nsmul_eq_mul]
  norm_num [mul_assoc]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
