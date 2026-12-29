module

public import Order25FifthCensusStatement
public import Order25UnionDouble
import Order25UnionTransport
import Order25UnionSize

public section

/- Restrict the existing ordinary-code involution to the actual two-arm predicate.
   Every fixed code survives, including its original physical label. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.Intersection

open scoped Classical
open Order25.RowIncidence.Physical
  (UnionDeck OrdCode code code_eq lift code_lift rotate rotate_code rotate_twice
   Immobile fixed_code arm_iff ordinary_flip total_fixed serial serial_injective)


/-- The ordinary class has nontrivial translation kernels on both sides. -/
@[expose]
def selected (x : OrdCode) : Prop := both (lift x).val

theorem transport {H G : UnionDeck} (e : code H = code G) :
    both H.val ↔ both G.val := by
  have same := (code_eq H G).mp e
  have r := arm_iff same
  have c := arm_iff (ordinary_flip same)
  exact ⟨fun h => ⟨⟨G.property.1,r.mp h.1.2⟩,c.mp h.2⟩,
         fun h => ⟨⟨H.property.1,r.mpr h.1.2⟩,c.mpr h.2⟩⟩

theorem selected_code (H : UnionDeck) : selected (code H) ↔ both H.val :=
  transport (H := lift (code H)) (G := H) (code_lift (code H))

theorem selected_rotate (x : OrdCode) : selected (rotate x) ↔ selected x := by
  let H := lift x
  have e : rotate x = code (_root_.Order25.RowIncidence.Physical.turn H) := by
    rw [← rotate_code]
    exact congrArg rotate (code_lift x).symm
  rw [e,selected_code]
  change both (turn H.val) ↔ both H.val
  have ht := (_root_.Order25.RowIncidence.Physical.turn H).property.1
  exact ⟨fun h => ⟨⟨H.property.1,h.2⟩,h.1.2⟩,
         fun h => ⟨⟨ht,h.2⟩,h.1.2⟩⟩

theorem fixed_selected {x : OrdCode} (e : rotate x = x) : selected x := by
  let H := lift x
  have s : rotate (code H) = code H := by
    change rotate (code (lift x)) = code (lift x)
    rw [code_lift,e]
  have r := arm_iff ((fixed_code H).mp s)
  rcases H.property.2 with h|h
  · exact ⟨⟨H.property.1,h⟩,r.mpr h⟩
  · exact ⟨⟨H.property.1,r.mp h⟩,h⟩

/-- Ordinary classes in the intersection of the row and column subclasses. -/
abbrev Centre := {x : OrdCode // selected x}

/-- Transpose on the ordinary classes in the intersection. -/
@[expose]
def reflect (x : Centre) : Centre :=
  ⟨rotate x.val,(selected_rotate _).mpr x.property⟩

theorem reflect_twice (x : Centre) : reflect (reflect x) = x :=
  Subtype.ext (rotate_twice _)

/-- Ordinary classes in the intersection that transpose preserves. -/
abbrev Fixed := {x : Centre // reflect x = x}

/-- Restriction to the intersection accounts for all transpose-stable ordinary classes. -/
def fixedEquiv : Fixed ≃ Immobile where
  toFun y := ⟨y.val.val,congrArg (fun x : Centre => x.val) y.property⟩
  invFun y := ⟨⟨y.val,fixed_selected y.property⟩,Subtype.ext y.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

theorem fixed_size : Nat.card Fixed = 820 :=
  (Nat.card_congr fixedEquiv).trans total_fixed

/-- A numerical index used to choose between two orientations of a class. -/
@[expose]
def score (x : Centre) : ℕ := serial x.val

theorem score_injective : Function.Injective score :=
  fun _ _ h => Subtype.ext (serial_injective h)

/-- The orientation with smaller index, also retaining every fixed class once. -/
abbrev Kept := {x : Centre // score x ≤ score (reflect x)}

end LegendrePairs.Order25.FifthCensus.Intersection
end
