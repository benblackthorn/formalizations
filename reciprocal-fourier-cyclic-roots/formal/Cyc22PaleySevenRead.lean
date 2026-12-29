module

public import Cyc22PaleySevenError
import Mathlib.Data.Finset.Insert
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

theorem Gaps.three_terms {C D : Keys} {h a b : F} (g : Gaps C D h a b)
    (E : F → ℂ) (he : ∀ r ∈ C ∪ D, E r = 0)
    (q : C22ProjectiveRoot) (x y : F) :
    (∑ r : F, E r * capWave q ((h-r)*x)) =
      E h + (E a*capWave q ((h-a)*y))*capWave q ((a-h)*(y-x)) +
        (E b*capWave q ((h-b)*y))*capWave q ((b-h)*(y-x)) := by
  have hs : h ∉ ({a,b} : Keys) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨g.left,g.right⟩
  have ht : a ∉ ({b} : Keys) := by simpa using g.sep
  calc
    _ = ∑ r ∈ ({h,a,b} : Keys), E r * capWave q ((h-r)*x) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      rw [he r (g.outside r hr),zero_mul]
    _ = _ := by
      rw [Finset.sum_insert hs,Finset.sum_insert ht,Finset.sum_singleton,
        sub_self,zero_mul,capWave_zero,mul_one,← add_assoc,mul_assoc,mul_assoc,
        ← capWave_add,← capWave_add,
        show (h-a)*y+(a-h)*(y-x)=(h-a)*x by ring,
        show (h-b)*y+(b-h)*(y-x)=(h-b)*x by ring]

variable {q : C22ProjectiveRoot} {y h a b : F} {c : Bool} {X C D : Keys} {A B : Signal}

theorem read_omissions (v : ChannelsAt q X {y} C D A B)
    (hp : C ⊆ unshift h (colour c)) (hn : D ⊆ unshift h (colour (!c)))
    (g : Gaps C D h a b) (hb : B y ≠ 0) :
    ∃ K L M T, ToneFit q (a-h) (b-h) (reflectKeys y (Xᶜ)) K L M T := by
  let E := remainderAt q A B (unshift h (colour c)) (unshift h (colour (!c)))
  have he : ∀ r ∈ C ∪ D, E r = 0 :=
    fun _ hr => remainder_kill hp hn (colour_hole h c).separate v hr
  refine ⟨E h,E a*capWave q ((h-a)*y),E b*capWave q ((h-b)*y),
    B y*capWave q (h*y)*colourValue q c false,sub_ne_zero.mpr g.left.symm,
    sub_ne_zero.mpr g.right.symm,fun f => g.sep (by
      simpa only [sub_add_cancel] using congrArg (fun t => t+h) f),
    mul_ne_zero (mul_ne_zero hb (capWave_ne q _)) (colour_amplitude_ne q c),?_⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  rw [← g.three_terms E he q x y]
  unfold E
  rw [remainder_sum v (Finset.mem_compl.mp hx),recentre_unshift,recentre_unshift,
    wave_digit,mul_assoc (B y * capWave q (h*y))]

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
