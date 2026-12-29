module

public import Cyc22RestOrder
public import Cyc22IntegralMass

/-! A centered physical layout with all original labels available for return. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed

attribute [local instance] primeFact

theorem center_offset {V : Keys} (hv : V.card = 3) {l : F} (hl : l ≠ 0) :
    ∃ c : F, IntegralJet.total (copy c l V) = 0 := by
  let c := -(l*IntegralJet.total V)/3
  have he : c*3 = -(l*IntegralJet.total V) := div_mul_cancel₀ _ (by decide : (3:F) ≠ 0)
  refine ⟨c, ?_⟩
  have hi : Set.InjOn (fun r : F => c+l*r) ↑V :=
    fun _ _ _ _ hx => affine_inj c hl hx
  unfold IntegralJet.total copy
  rw [Finset.sum_image hi, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, hv]
  simp only [Nat.cast_ofNat]
  change 3*c+l*IntegralJet.total V = 0
  rw [mul_comm, he, neg_add_cancel]

/-- Affine placement of both column sets with a centered three-site row block. -/
structure Layout (p : Masks) (U V : Keys) (k c l a b : F) : Prop where
  scale : l ≠ 0
  good : Good a b
  rows : First p U V
  even : keys p.2 0 = copy k l (bright a b)
  odd : keys p.2 1 = copy k l (shadow a b)
  size₁ : (copy c l U).card = 6
  size₂ : (copy c l V).card = 3
  centered : IntegralJet.total (copy c l V) = 0

theorem actual_layout {q : C22ProjectiveRoot} {p : Masks}
    (h : Actual q p) (hb : Balanced p) :
    ∃ U V k c l a b A B, Layout p U V k c l a b ∧
      ChannelsAt q (copy c l U) (copy c l V) (bright a b) (shadow a b) A B := by
  obtain ⟨k,l,a,b,hl,hg,he,ho⟩ := chart_columns h hb
  obtain ⟨U,V,A,B,r,hu,hv,hc⟩ := first_rows h
  obtain ⟨c, h0⟩ := center_offset hv hl
  rw [he,ho] at hc
  exact ⟨U,V,k,c,l,a,b,_,_,⟨hl,hg,r,he,ho,(copy_card _ _ hl).trans hu,
    (copy_card _ _ hl).trans hv,h0⟩,push_channels hl hc⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
