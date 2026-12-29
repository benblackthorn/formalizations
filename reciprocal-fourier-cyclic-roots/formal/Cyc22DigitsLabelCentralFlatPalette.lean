module

public import Cyc22DigitsLabelCentralFlatPolarity
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (marks Sides)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Translated fifth-power color class. -/
@[expose] def palette (h : F) (d : Bool) : Keys :=
  (colour d).image fun x => x+h

theorem palette_mem {x h : F} {d : Bool} :
    x ∈ palette h d ↔ (x-h)^5 = tone d := by
  rw [palette,Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [add_sub_cancel_right]
    exact colour_mem.mp hy
  · exact fun he => ⟨x-h,colour_mem.mpr he,sub_add_cancel x h⟩

theorem palette_size (h : F) (d : Bool) : (palette h d).card = 5 := by
  have hi : Function.Injective (fun x : F => x+h) := fun _ _ he => add_right_cancel he
  exact (Finset.card_image_of_injective _ hi).trans (colour_size d)

theorem palette_mean (h : F) (d : Bool) : centreKey (palette h d) = h := by
  have hi : Function.Injective (fun x : F => x+h) := fun _ _ he => add_right_cancel he
  rw [centreKey,palette_size,palette,Finset.sum_image hi.injOn,Finset.sum_add_distrib,
    colour_sum,zero_add,Finset.sum_const,nsmul_eq_mul,colour_size,mul_comm]
  exact mul_div_cancel_right₀ _ (by decide)

theorem palette_sound (h : F) (d : Bool) :
    Transversal (palette h d)ᶜ (palette h d) h (tone d) := by
  have he (x : F) : x ∈ palette h d ↔ (x-h)^5 = (tone d)^5 := by
    rw [tone_fifth,palette_mem]
  have hn : h ∉ palette h d := by
    intro hm
    have hm' := palette_mem.mp hm
    rw [sub_self,zero_pow (by decide : 5 ≠ 0)] at hm'
    exact tone_ne d hm'.symm
  refine ⟨Finset.disjoint_left.mpr (fun _ hx => Finset.mem_compl.mp hx),?_,
    palette_size h d,palette_mean h d,
    ⟨tone_ne d,fun x _ hx e => hx ((he x).mpr e),fun x hx _ => (he x).mp hx⟩,
    Finset.mem_compl.mpr hn,he⟩
  ext x
  rw [Finset.mem_union,Finset.mem_compl]
  exact ⟨fun _ => Finset.mem_univ _,fun _ => (Classical.em _).symm⟩

theorem palette_exact {C D : Keys} {h a : F} (hp : Transversal C D h a) :
    C = Dᶜ ∧ ∃ d, D = palette h d := by
  constructor
  · ext x
    rw [Finset.mem_compl]
    exact ⟨fun hx => Finset.disjoint_left.mp hp.disjoint hx,
      fun hx => (Finset.mem_union.mp (show x ∈ C ∪ D by rw [hp.full]; exact Finset.mem_univ _))
        |>.resolve_right hx⟩
  · rcases marks hp.paint.unit with ⟨h₁,_⟩|⟨h₁,_⟩
    · refine ⟨true,?_⟩
      ext x
      rw [hp.negative,palette_mem,h₁]; rfl
    · refine ⟨false,?_⟩
      ext x
      rw [hp.negative,palette_mem,h₁]; rfl

theorem palette_inj : Function.Injective (fun p : F × Bool => palette p.1 p.2) := by
  rintro ⟨h,d⟩ ⟨k,e⟩ (he : palette h d = palette k e)
  have ht : h = k := (palette_mean h d).symm.trans
    ((congrArg centreKey he).trans (palette_mean k e))
  subst k
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (palette h d).card by
    rw [palette_size]
    decide)
  have hy : x ∈ palette h e := he ▸ hx
  have hde := tone_inj ((palette_mem.mp hx).symm.trans (palette_mem.mp hy))
  rw [hde]

theorem palette_card :
    (Finset.univ.image (fun p : F × Bool => palette p.1 p.2)).card = 22 := by
  rw [Finset.card_image_of_injective _ palette_inj,Finset.card_univ,Fintype.card_prod,
    ZMod.card]
  decide

/-- Necessary original labels. This does not assert any
dependence for a freely chosen row mask with these sizes. -/
theorem zero_columns {U V : Shore} {q : C22ProjectiveRoot}
    (hm : (U,V) ∈ sectorMasks q 0) :
    ∃ X Y h d, Sides U X Y ∧ X.card = 9 ∧ Y.card = 2 ∧
      Sides V (palette h d)ᶜ (palette h d) := by
  obtain ⟨X,Y,C,D,a,hX,hC,hx,hy,_,ht⟩ := zero_needs_palette hm
  obtain ⟨h₀,d,hd⟩ := palette_exact ht
  exact ⟨X,Y,centreKey D,d,hX,hx,hy,by rw [← hd,← h₀]; exact hC⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
