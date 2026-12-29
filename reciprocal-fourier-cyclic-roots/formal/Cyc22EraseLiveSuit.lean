module

public import Cyc22EraseLivePivotMeans

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical

/-- Ordered quadruple of keys with a designated first entry. -/
structure Suit where
  /-- Distinguished key of the ordered suit. -/
  a : Key
  /-- First nonbase key of the ordered suit. -/
  b : Key
  /-- Second nonbase key of the ordered suit. -/
  c : Key
  /-- Third nonbase key of the ordered suit. -/
  d : Key

/-- Underlying set of keys in a suit. -/
@[expose] def Suit.keys (s : Suit) : Finset Key := {s.a,s.b,s.c,s.d}

/-- Pairwise distinctness of the four keys of a suit. -/
abbrev Suit.Proper (s : Suit) : Prop :=
  s.a ∉ ({s.b,s.c,s.d} : Finset Key) ∧ s.b ∉ ({s.c,s.d} : Finset Key) ∧ s.c ≠ s.d

theorem Suit.four (s : Suit) (e : s.Proper) : s.keys.card = 4 := by
  have sep : s.c ∉ ({s.d} : Finset Key) := by simpa only [Finset.mem_singleton] using e.2.2
  rw [keys,Finset.card_insert_of_notMem e.1, Finset.card_insert_of_notMem e.2.1,
    Finset.card_insert_of_notMem sep,
    Finset.card_singleton]

theorem Suit.total {K : Type} [AddCommMonoid K] (s : Suit) (e : s.Proper)
    (f : Key → K) : (∑ k ∈ s.keys, f k) = f s.a + (f s.b + (f s.c + f s.d)) := by
  have sep : s.c ∉ ({s.d} : Finset Key) := by simpa only [Finset.mem_singleton] using e.2.2
  rw [keys,Finset.sum_insert e.1,Finset.sum_insert e.2.1,
    Finset.sum_insert sep,
    Finset.sum_singleton]

/-- Dilation of every key in a suit by the same field element. -/
@[expose] def Suit.scale (s : Suit) (r : Key) : Suit := ⟨r*s.a,r*s.b,r*s.c,r*s.d⟩

theorem Suit.mul_in (s : Suit) {r : Key} (nz : r ≠ 0) (x : Key) :
    r*x ∈ (s.scale r).keys ↔ x ∈ s.keys := by
  have inj (k : Key) : r*x = r*k ↔ x = k := by
    constructor
    · intro h
      apply sub_eq_zero.mp
      exact cancel _ _ nz (by rw [mul_sub,h,sub_self])
    · intro h
      rw [h]
  simp only [keys,scale,Finset.mem_insert,Finset.mem_singleton,inj]

/-- Four representative quadruples for the centered suit check. -/
@[expose] def face : Fin 4 → Suit
  | 0 => ⟨3,8,4,7⟩
  | 1 => ⟨2,9,5,6⟩
  | 2 => ⟨0,1,2,8⟩
  | _ => ⟨1,2,3,5⟩

theorem faces : ∀ i : Fin 4, (face i).Proper := by decide

/-- Coverage of zero-sum key sets by nonzero dilates of the four faces. -/
abbrev IsFace (T : Finset Key) : Prop :=
  keySum T = 0 → ∃ i : Fin 4, ∃ r : Key, r ≠ 0 ∧ T = ((face i).scale r).keys

theorem complete (T : Finset Key) (card : T.card = 4) : IsFace T := by
  have check : ∀ U : ↥((Finset.univ : Finset Key).powersetCard 4), IsFace U.val := by
    unfold IsFace
    decide +kernel
  exact check ⟨T,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card⟩⟩

/-- Five tabulated sets of four keys for the determinant sweep. -/
@[expose] def row : Fin 5 → Finset Key
  | 0 => {3,6,8,9}
  | 1 => {3,7,9,10}
  | 2 => {2,7,9,10}
  | 3 => {2,5,7,8}
  | _ => {3,4,7,10}

theorem tabulated {M : Finset Key} (s : Other M) : ∃ n, M = row n := by
  rcases s with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
