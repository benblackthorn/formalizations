module

public import Cyc22DigitsLabelCentralFlatQuadSevenHead
public import Cyc22DigitsLabelCentralFlatQuadSevenLower
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {s t : Tile} {a d x w v j g : F} {k : Hand}

/-- Negative of the combined sums of the two five-site sets. -/
abbrev reserve (D J : Keys) : F := -((∑ i ∈ D, i) + (∑ i ∈ J, i))

open C22Incidence.CentralFold.QuadJets.Seven.Low (exchange)

/-- Set obtained by replacing the marked member with the reserved residue. -/
abbrev adjacent := @exchange

/-- Last set after the prescribed neighbor replacement. -/
abbrev nextJ (s : Tile) (j : F) := adjacent s.J j (reserve s.D s.J)

/-- The semantic interface to the support and single-neighbour
lemmas. The first branch concerns an already selected sign.
The second compares with the exact same q and other three sets. -/
abbrev Neighbours (q : C22ProjectiveRoot) :=
  ∀ {Y T D J : Keys}, Frame Y T D J → ∀ {A B : Signal},
    ChannelsAt q Tᶜ Y Dᶜ J A B →
    (reserve D J ∈ J → channelBin q A B ≠ (0,1)) ∧
    ∀ {j : F}, j ∈ J → reserve D J ∉ J →
      (channelBin q A B = (0,1) ↔ Singular q Y T D (adjacent J j (reserve D J)))

theorem move_reserve (hf : Frame Y T D J) (w : F) (hd : d ≠ 0) :
    reserve (changeKeys w d D) (changeKeys w d J) = changeKey w d (reserve D J) := by
  unfold reserve
  rw [move_sum (fun i => i) w hd,move_sum (fun i => i) w hd]
  simp only [changeKey,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    hf.d,hf.j,show ((5 : ℕ) : F) = 5 by decide]
  rw [← Finset.mul_sum D (fun i => i) d,← Finset.mul_sum J (fun i => i) d]
  have hz : (11 : F) * w = 0 := by rw [show (11 : F) = 0 by decide,zero_mul]
  calc
    _ = w + d * (-((∑ i ∈ D, i) + (∑ i ∈ J, i))) - (11 : F) * w := by ring
    _ = _ := by rw [hz,sub_zero]

theorem move_adjacent (w : F) (hd : d ≠ 0) (J : Keys) (j g : F) :
    adjacent (changeKeys w d J) (changeKey w d j) (changeKey w d g) =
      changeKeys w d (adjacent J j g) := by
  ext u
  obtain ⟨i,rfl⟩ := (changeEquiv w hd).surjective u
  change changeKey w d i ∈ adjacent (changeKeys w d J) (changeKey w d j) (changeKey w d g) ↔
    changeKey w d i ∈ changeKeys w d (adjacent J j g)
  rw [change_mem w hd]
  simp only [adjacent,exchange,Finset.mem_insert,Finset.mem_erase,(change_inj w hd).eq_iff,
    change_mem w hd,ne_eq]

theorem compose_keys (x a w d : F) (D : Keys) :
    changeKeys x a (changeKeys w d D) = changeKeys (x+a*w) (a*d) D := by
  have hh : changeKey x a ∘ changeKey w d = changeKey (x+a*w) (a*d) := by
    funext i
    simp only [Function.comp_apply,changeKey]
    ring
  rw [changeKeys,changeKeys,changeKeys,Finset.image_image,hh]

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
