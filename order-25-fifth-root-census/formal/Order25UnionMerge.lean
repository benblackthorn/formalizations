module

public import Order25UnionRotate

/-! Identify classes under transposition by selecting minimum-rank representatives. -/

public section

noncomputable section
namespace Order25.RowIncidence.Physical
open LegendrePairs.Order25.Lines (PhysicalOrd)

/-- Keep the members of each transpose orbit of minimal rank. An injective ranking selects one.
-/
abbrev Wide (r : OrdCode → ℕ) := {x : OrdCode // r x ≤ r (rotate x)}

variable (r : OrdCode → ℕ)

/-- Choose the class of lower rank from a transpose pair, keeping the input in case of equality. -/
def prefer (x : OrdCode) : OrdCode :=
  if r x ≤ r (rotate x) then x else rotate x

theorem lower (x : OrdCode) : r (prefer r x) ≤ r (rotate (prefer r x)) := by
  unfold prefer
  by_cases h : r x ≤ r (rotate x)
  · rw [ite_eq_left h]
    exact h
  · rw [ite_eq_right h,rotate_twice]
    omega

theorem appears (x : OrdCode) : prefer r x = x ∨ prefer r x = rotate x := by
  unfold prefer
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem unchanged (hi : Function.Injective r) (x : OrdCode) :
    prefer r (rotate x) = prefer r x := by
  unfold prefer
  rw [rotate_twice]
  by_cases h : r x ≤ r (rotate x)
  · rw [ite_eq_left h]
    by_cases e : r (rotate x) ≤ r x
    · rw [ite_eq_left e]
      exact hi (Nat.le_antisymm e h)
    · rw [ite_eq_right e]
  · have e : r (rotate x) ≤ r x := by omega
    rw [ite_eq_right h,ite_eq_left e]

theorem prefer_eq (hi : Function.Injective r) (x y : OrdCode) :
    prefer r x = prefer r y ↔ x = y ∨ rotate x = y := by
  constructor
  · intro e
    rcases appears r x with a | a <;> rcases appears r y with b | b
    · exact Or.inl (a.symm.trans (e.trans b))
    · exact Or.inr ((congrArg rotate (a.symm.trans (e.trans b))).trans (rotate_twice y))
    · exact Or.inr (a.symm.trans (e.trans b))
    · exact Or.inl ((rotate_twice x).symm.trans
        ((congrArg rotate (a.symm.trans (e.trans b))).trans (rotate_twice y)))
  · rintro (e | e)
    · rw [e]
    · rw [← e,unchanged r hi]

/-- Assign a matrix in the union the preferred class from its transpose pair. -/
@[expose]
def merged (H : UnionDeck) : Wide r := ⟨prefer r (code H),lower r _⟩

theorem merged_onto : Function.Surjective (merged r) := by
  intro x
  obtain ⟨H,e⟩ := onto x.val
  refine ⟨H,Subtype.ext ?_⟩
  change prefer r (code H) = x.val
  rw [e,prefer,ite_eq_left x.property]

theorem merged_eq (hi : Function.Injective r) (H G : UnionDeck) :
    merged r H = merged r G ↔
      PhysicalOrd H.val G.val ∨ PhysicalOrd (flip H.val) G.val := by
  have v : merged r H = merged r G ↔ prefer r (code H) = prefer r (code G) :=
    ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  rw [v,prefer_eq r hi,rotate_code,code_eq,code_eq]; rfl

end Order25.RowIncidence.Physical
