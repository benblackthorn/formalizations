module

public import Cyc22EraseLiveThreeArms

public section

/- Normalizing only a *selected* pair of the three true keys gives two
   third-key possibilities. No assumed affine law for a hidden permutation. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary

/-- Two starting keys and a Boolean choice for normalizing the third key. -/
@[expose] def code (y : Axis) : Axis × Axis × Bool :=
  match y.val with
  | 2 => (0,1,false)
  | 3 => (0,1,true)
  | 4 => (0,4,true)
  | 5 => (5,0,true)
  | 6 => (0,6,false)
  | 7 => (7,1,true)
  | 8 => (1,8,true)
  | 9 => (1,0,true)
  | _ => (1,0,false)

/-- Extrapolation from two keys with multiplier two or three. -/
@[expose] def third (b : Bool) (u v : Axis) := if b then 3*v-2*u else 2*v-u

theorem reorder : ∀ y : Axis, y ≠ 0 → y ≠ 1 →
    let c := code y
    let T := Triple.triple (I y)
    c.1 ≠ c.2.1 ∧ c.1 ∈ T ∧ c.2.1 ∈ T ∧ third c.2.2 c.1 c.2.1 ∈ T := by decide

theorem carry {a : Gate.Step} {p : LiveTwo.K11 ≃ LiveTwo.K11}
    (act : LiveTwo.SplitAction true a p) (b : Bool) :
    p (if b then 3 else 2) = third b (p 0) (p 1) := by
  have inj : ∀ x y : Axis, od x = od y → x = y := by decide
  have link (x : Axis) : od (p x) = Gate.act a (od x) := by
    rw [← od_tag,← od_tag]
    exact (act true x).symm
  apply inj
  cases b
  · have e : ∀ x y : Axis, od (2*y-x) = 2*od y-od x := by decide
    have z : od 2 = 2*od 1-od 0 := by decide
    change od (p 2) = od (2*p 1-p 0)
    rw [e,link,link,link,z]
    change a.1.val*(2*od 1-od 0)+a.2 =
      2*(a.1.val*od 1+a.2)-(a.1.val*od 0+a.2)
    ring
  · have e : ∀ x y : Axis, od (3*y-2*x) = 3*od y-2*od x := by decide
    have z : od 3 = 3*od 1-2*od 0 := by decide
    change od (p 3) = od (3*p 1-2*p 0)
    rw [e,link,link,link,z]
    change a.1.val*(3*od 1-2*od 0)+a.2 =
      3*(a.1.val*od 1+a.2)-2*(a.1.val*od 0+a.2)
    ring

variable {a : Gate.Step} {p : LiveTwo.K11 ≃ LiveTwo.K11}

theorem short_pull (act : LiveTwo.SplitAction true a p) (S : Finset G) (x : Axis) :
    x ∈ short (LiveTwo.pullMask a S) ↔ p x ∈ short S := by
  rw [short_tag,short_tag]
  exact LiveTwo.layer_pull act S true x

theorem keep (act : LiveTwo.SplitAction true a p) (S : Finset G) :
    (short (LiveTwo.pullMask a S)).card = (short S).card ∧
    (doubled (LiveTwo.pullMask a S)).card = (doubled S).card := by
  refine ⟨LiveTwo.key_card p _ _ (short_pull act S),?_⟩
  rw [both_tag,both_tag]
  exact LiveTwo.key_card p _ _ (LiveTwo.pair_pull act S)

theorem columns {R C : Finset G} (seats : Seats R C) :
    ∃ b : Gate.Step, (short (LiveTwo.pullMask b C)).card = 3 ∧
      (doubled (LiveTwo.pullMask b C)).card = (doubled C).card ∧
      0 ∈ short (LiveTwo.pullMask b C) ∧ 1 ∈ short (LiveTwo.pullMask b C) ∧
      (2 ∈ short (LiveTwo.pullMask b C) ∨ 3 ∈ short (LiveTwo.pullMask b C)) := by
  obtain ⟨y,sep,e⟩ := short_key seats.narrow seats.beginKeys.1 seats.beginKeys.2
  obtain ⟨ne,u,v,w⟩ := reorder y (Ne.symm sep.2.1) (Ne.symm sep.2.2)
  obtain ⟨b,p,f,g,act⟩ := LiveTwo.lift_slots true _ _ ne
  obtain ⟨size,pairs⟩ := keep act C
  refine ⟨b,size.trans seats.narrow,pairs,?_,?_,?_⟩
  · rw [short_pull act,f,e]
    exact u
  · rw [short_pull act,g,e]
    exact v
  have z : (if (code y).2.2 then 3 else 2) ∈ short (LiveTwo.pullMask b C) := by
    rw [short_pull act,carry act,f,g,e]
    exact w
  cases h : (code y).2.2
  · left
    simpa [h] using z
  · right
    simpa [h] using z

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
