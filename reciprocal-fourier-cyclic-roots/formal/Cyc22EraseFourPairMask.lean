module

public import Cyc22EraseFourPairOriginal
public import Cyc22EraseFourPairBits

public section

open Cyc22.Shared93 renaming Key → Z

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
open scoped BigOperators Classical
open Cyc22Tiny11 Cyc22Tiny11.Orbit.PairGate
open Split.Tiny

variable {q : ℂ} {A V : Finset G}

/-- Long layer r outside c+half s, and only the opposite bit there. -/
@[expose] def stripe (r : Bool) (T : Finset Frame.K) := Frame.put r (T,T)

/-- Striped support built from a translated Paley half. -/
@[expose] def plain (r s : Bool) (c : Z) : Finset G := stripe r (shift c (half s))

theorem stripe_size (r : Bool) (T : Finset Frame.K) :
    (stripe r T).card = 11 ∧ minoritySize (stripe r T) = min (11-T.card) T.card ∧
      doubled (stripe r T) = 0 := by
  obtain ⟨ca,ma,da⟩ := Frame.put_sizes r (T,T)
  have le : T.card ≤ 11 := by
    simpa only [Frame.K,Split.Key,Fintype.card_fin] using Finset.card_le_univ T
  refine ⟨ca.trans (Nat.sub_add_cancel le),ma,da.trans ?_⟩
  simp

theorem plain_size (r s : Bool) (c : Z) :
    (plain r s c).card = 11 ∧ minoritySize (plain r s c) = 5 ∧ doubled (plain r s c) = 0 := by
  obtain ⟨a,b,d⟩ := stripe_size r (shift c (half s))
  have n : (half s).card = 5 := (by decide : ∀ t : Bool, (half t).card = 5) s
  rw [shift_card,n] at b
  exact ⟨a,b,d⟩

theorem stripe_read (r b : Bool) (T : Finset Frame.K) (x : Z) :
    marked (stripe r T) b x ↔ b = (if Picks.key x ∈ T then !r else r) := by
  unfold marked stripe
  rw [← Split.in_layer,Frame.read_bit]
  cases r <;> cases b <;> by_cases h : Picks.key x ∈ T <;> simp [h]

theorem reconstruct (ca : A.card = 11) {p : Z → Bool} (sel : ∀ x, marked A (p x) x)
    {c : Z} (rot : ∀ x, p (4*x+c) = p (x+c)) (wide : 2 ≤ minoritySize A) :
    ∃ r s, A = plain r s c := by
  let U := outside (p c) (p (1+c)) (p (2+c))
  let T := shift c U
  have read (x : Z) : p x = (if Picks.key x ∈ T then !(p c) else p c) := by
    have g := actual_bits rot (x-c)
    have h := shift_read c (x-c) U
    rw [sub_add_cancel] at g h
    change Picks.key x ∈ T ↔ _ at h
    simp only [h]
    exact g
  have eq : stripe (p c) T = A := by
    refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq (ca.trans (stripe_size (p c) T).1.symm))
    intro i hi
    let b := (Split.peel i).1
    let x := Picks.residue (Split.peel i).2
    have at_i : Split.tag b (Picks.key x) = i := by
      unfold x b
      rw [Picks.key_residue,Split.tag_peel]
    rw [← at_i] at hi ⊢
    have e := (stripe_read (p c) b T x).mp hi
    rw [← read] at e
    rw [e]
    exact sel x
  have w := (stripe_size (p c) T).2.1
  rw [eq] at w
  rw [w] at wide
  have card : T.card = U.card := shift_card c U
  rw [card] at wide
  obtain ⟨s,h⟩ := two_sides (p c) (p (1+c)) (p (2+c)) wide
  refine ⟨p c,s,eq.symm.trans ?_⟩
  change U = half s at h
  unfold plain T
  rw [h]

theorem actual_mask (hq : IsPrimitiveRoot q 22) (ca : A.card = 11)
    (cv : V.card = 11) (empty : doubled A = 0) (two : doubled V = 2)
    (wide : 2 ≤ minoritySize A) (ten : (subFourier q A V).rank = 10) :
    ∃ (r s : Bool) (c : Z), A = plain r s c := by
  obtain ⟨p,P,sel,order⟩ := actual_order hq ca cv empty two wide ten
  obtain ⟨c,rot⟩ := centre P order
  obtain ⟨r,s,e⟩ := reconstruct ca sel rot wide
  exact ⟨r,s,c,e⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
end
