module

public import Order25FifthIntersectionRestrict
import Order25UnionSeven
import Order25FifthCensusImages
import Order25FifthCensusCells

public section

/- Change the representatives in each eligible cell while keeping the restricted serial
comparison fixed. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.Intersection

open scoped Classical
open Order25.RowIncidence.Physical
  (UnionDeck code code_eq lift code_lift rotate rotate_twice serial serial_injective
   prefer lower appears merged merged_eq seven)


/-- Labelled census matrices with translations on both sides. -/
abbrev Board := {H : UnionDeck // both H.val}

/-- Forget the translation conditions and retain the underlying complex matrix. -/
def read (H : Board) : Square := H.val.val

theorem inside (H : Board) : both (read H) := H.property

theorem cover (H : Square) (h : both H) : ∃ x, read x = H :=
  ⟨⟨⟨H,h.1.1,Or.inl h.1.2⟩,h⟩,rfl⟩

/-- Read the ordinary intersection class of a labelled matrix. -/
def decode (H : Board) : Centre :=
  ⟨code H.val,(selected_code H.val).mpr H.property⟩

theorem decode_onto : Function.Surjective decode := by
  intro x
  exact ⟨⟨lift x.val,x.property⟩,Subtype.ext (code_lift x.val)⟩

theorem selected_prefer (x : Centre) : selected (prefer serial x.val) := by
  rcases appears serial x.val with h|h
  · rw [h]; exact x.property
  · rw [h]; exact (selected_rotate _).mpr x.property

/-- Choose the lower indexed orientation of an ordinary intersection class. -/
def choose (x : Centre) : Kept :=
  ⟨⟨prefer serial x.val,selected_prefer x⟩,lower serial x.val⟩

theorem choose_kept (x : Kept) : choose x.val = x := by
  apply Subtype.ext
  apply Subtype.ext
  change prefer serial x.val.val = x.val.val
  rcases appears serial x.val.val with h|h
  · exact h
  · have d := lower serial x.val.val
    rw [h,rotate_twice] at d
    exact h.trans (serial_injective (le_antisymm d x.property))

/-- Assign a matrix in the intersection its class label after adjoining transpose. -/
def pick (H : Board) : Kept := choose (decode H)

theorem pick_onto : Function.Surjective pick := by
  intro x
  obtain ⟨H,h⟩ := decode_onto x.val
  exact ⟨H,(congrArg choose h).trans (choose_kept x)⟩

theorem ordinary_page (H G : Board) :
    ordinaryCell (read H) = ordinaryCell (read G) ↔ decode H = decode G := by
  have relation := Solution.same_on_union seven.2.2.2.2.1
    (read H) (read G) H.val.property G.val.property
  have step : decode H = decode G ↔ code H.val = code G.val :=
    ⟨fun e => congrArg (fun x : Centre => x.val) e,fun e => Subtype.ext e⟩
  exact relation.trans ((code_eq H.val G.val).symm.trans step.symm)

theorem enlarged_page (H G : Board) :
    enlargedCell (read H) = enlargedCell (read G) ↔ pick H = pick G := by
  have relation := Solution.same_on_union seven.2.2.2.2.2.2
    (read H) (read G) H.val.property G.val.property
  have step : pick H = pick G ↔ merged serial H.val = merged serial G.val :=
    ⟨fun e => Subtype.ext (congrArg (fun x : Kept => x.val.val) e),
      fun e => by
        have q := congrArg Subtype.val e
        exact Subtype.ext (Subtype.ext q)⟩
  exact relation.trans ((merged_eq serial serial_injective H.val G.val).symm.trans step.symm)

theorem ordinary_size : Nat.card (Catalogue both ordinaryCell) = Nat.card Centre := by
  obtain ⟨e,_⟩ := Solution.compare_images both ordinaryCell read inside cover
    decode decode_onto ordinary_page
  exact Nat.card_congr e

theorem enlarged_size : Nat.card (Catalogue both enlargedCell) = Nat.card Kept := by
  obtain ⟨e,_⟩ := Solution.compare_images both enlargedCell read inside cover
    pick pick_onto enlarged_page
  exact Nat.card_congr e

end LegendrePairs.Order25.FifthCensus.Intersection
end
