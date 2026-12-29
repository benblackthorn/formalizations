module

public import Cyc22EraseSplitTags
public import Cyc22FixtureKeyRead
public import Cyc22FixtureMomentZero

public section

open scoped BigOperators

/- The two input bits are independent. Key zero occurs at both
physical labels 0 and 11; the normalized singleton is the latter. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split renaming digit → bit
/-- Cyclic site obtained from a parity bit and a residue by CRT. -/
@[expose] def place (b : Bool) (t : F) : G := 12*(t.val:G)+11*(bit b:G)
/-- Residue keys of a shore at the chosen Boolean parity. -/
@[expose] def sheet (w : Shore) (b : Bool) : Finset F := keySet w (bit b)

theorem zero_labels : place false 0 = 0 ∧ place true 0 = 11 := by decide

theorem shift (b : Bool) : ∀ r t : F,
    place false t + place b r = place b (t+r) ∧
    place true t + place b r = place (!b) (t+r) := by
  cases b <;> decide

theorem row_labels (b : Bool) (r t : F) :
    place false t + place b r = place b (t+r) ∧
    11 + place b r = place (!b) r := by
  refine ⟨(shift b r t).1,?_⟩
  simpa only [zero_labels.2,zero_add] using (shift b r 0).2

theorem stretch (f : Bool) : ∀ d j : F,
    place true d * place f j = place f (d*j) := by
  cases f <;> decide

theorem place_back : ∀ (b : Bool) (t : F),
    (place b t).val % 2 = bit b ∧ residue (place b t) = t := by decide

theorem place_at : ∀ (i : G) (b : Bool),
    i.val % 2 = bit b → place b (residue i) = i := by decide

theorem place_inj (b : Bool) : Function.Injective (place b) := by
  intro i j h
  exact (place_back b i).2.symm.trans
    ((congrArg residue h).trans (place_back b j).2)

theorem sheet_mem (w : Shore) (b : Bool) (t : F) :
    t ∈ sheet w b ↔ place b t ∈ w := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hw,hb⟩ := Finset.mem_filter.mp hi
    rw [place_at i b hb]
    exact hw
  · intro h
    exact Finset.mem_image.mpr ⟨place b t,Finset.mem_filter.mpr
      ⟨h,(place_back b t).1⟩,(place_back b t).2⟩

theorem bit_split (b : Bool) (i : G) :
    i.val%2 = bit b ∨ i.val%2 = bit (!b) := by
  exact (by decide : ∀ (p : Bool) (x : G),
    x.val%2 = bit p ∨ x.val%2 = bit (!p)) b i

open Cyc22.Eleven.Fixture.Transport.Cover renaming width → sizes

theorem choose_long (w : Shore) :
    ∃ b : Bool, (sheet w b).card = labelMajority w ∧
      (sheet w b).card + (sheet w (!b)).card = w.card ∧
      (sheet w b ∩ sheet w (!b)).card = labelDoubles w := by
  unfold labelMajority labelDoubles
  rcases le_total (bitPart w 0).card (bitPart w 1).card with h|h
  · refine ⟨true,?_,?_,?_⟩
    · exact (key_count w 1).trans (max_eq_right h).symm
    · change (keySet w 1).card + (keySet w 0).card = w.card
      rw [key_count,key_count,add_comm,sizes]
    · exact congrArg Finset.card (Finset.inter_comm (keySet w 1) (keySet w 0))
  · refine ⟨false,?_,?_,rfl⟩
    · exact (key_count w 0).trans (max_eq_left h).symm
    · change (keySet w 0).card + (keySet w 1).card = w.card
      rw [key_count,key_count,sizes]

theorem split_sum {K : Type} [Field K] (b : Bool) (f : G → K) :
    (∑ i : G, f i) =
      (∑ t : F, f (place b t)) + (∑ t : F, f (place (!b) t)) := by
  let B := fun p => Finset.univ.image (place p)
  have sep : Disjoint (B b) (B (!b)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hi
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hj
    have a := (place_back b t).1
    have c := (place_back (!b) u).1
    rw [ht] at a
    rw [hu] at c
    exact (by decide : ∀ p : Bool, bit p ≠ bit (!p)) b (a.symm.trans c)
  have all : B b ∪ B (!b) = Finset.univ := by
    ext i
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    rcases bit_split b i with h|h
    · exact Or.inl (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,place_at i b h⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,place_at i (!b) h⟩)
  have each (p : Bool) : (∑ i ∈ B p, f i) = ∑ t : F, f (place p t) :=
    Finset.sum_image (fun _ _ _ _ e => place_inj p e)
  rw [← each b,← each (!b),← Finset.sum_union sep,all]

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
