module

public import Order25LinesEntries
public import Order25LinesActor
import Order25LinesMoves
import Order25LinesRecognition
import Order25LinesReach
import Order25LinesComparison

/-! Map the chart quotient onto ordinary matrix classes and identify its fibres. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Labelled fifth-root Hadamard matrices with a nonzero projective row translation. -/
abbrev Deck := {H : Square // Butson H ∧ RowArm H}

theorem by_read {H G : Square} {B C : Chart} (h : Decodes H B) (k : Decodes G C) :
    PhysicalOrd H G ↔ Ordinary B C :=
  (physical_reach h k).trans (ordinary_iff_reach B C).symm

theorem reading (H : Deck) : ∃ B : Chart, Decodes H.val B :=
  (row_arm_iff H.val).mp H.property

/-- The relation on actual labelled physical matrices, not on their
    measured features. The middle reading is shared in transitivity. -/
def deckSetoid : Setoid Deck where
  r H G := PhysicalOrd H.val G.val
  iseqv := by
    constructor
    · intro H
      obtain ⟨B,h⟩ := reading H
      exact (by_read h h).mpr (ordinary_id B)
    · intro H G he
      obtain ⟨B,h⟩ := reading H
      obtain ⟨C,k⟩ := reading G
      exact (by_read k h).mpr ((by_read h k).mp he).back
    · intro H G K he hf
      obtain ⟨B,h⟩ := reading H
      obtain ⟨C,k⟩ := reading G
      obtain ⟨D,l⟩ := reading K
      exact (by_read h l).mpr (ordinary_comp ((by_read h k).mp he) ((by_read k l).mp hf))

/-- Ordinary monomial classes of the matrices with a projective row translation. -/
abbrev Classes := Quotient deckSetoid

/-- Pass from a labelled matrix with a row translation to its ordinary class. -/
@[expose]
def tag (H : Deck) : Classes := Quotient.mk deckSetoid H

theorem tag_eq (H G : Deck) : tag H = tag G ↔ PhysicalOrd H.val G.val :=
  ⟨Quotient.exact,Quotient.sound (s := deckSetoid) (a := H) (b := G)⟩

/-- Evaluate a chart to obtain a fifth-root Hadamard matrix with a row translation. -/
@[expose]
noncomputable def realizeChart (B : Chart) : Deck :=
  ⟨table (A B), by exact (row_arm_iff _).mpr ⟨B,chart_decodes B⟩⟩

theorem stays {B C : Chart} (h : Same B C) : Reach B C := by
  obtain ⟨⟨a,c,ha,hπ⟩,⟨f,t,b,d,hD⟩⟩ := h
  refine ⟨Equiv.refl _,1,0,f,t,a,b,c,d,one_ne_zero,ha,?_,?_⟩
  · simpa only [one_mul,add_zero,Equiv.refl_apply] using hπ
  · simpa only [one_mul,add_zero,Equiv.refl_apply] using hD

/-- Assign the ordinary matrix class to a chart modulo the local phase and output changes. -/
noncomputable def q : Config → Classes :=
  Quotient.lift (fun B => tag (realizeChart B)) (by
    intro B C h
    exact (tag_eq (realizeChart B) (realizeChart C)).mpr
      ((physical_reach (chart_decodes B) (chart_decodes C)).mpr (stays h)))

theorem q_read {H : Deck} {B : Chart} (h : Decodes H.val B) :
    q (point B) = tag H :=
  (tag_eq (realizeChart B) H).mpr ((by_read (chart_decodes B) h).mpr (ordinary_id B))

theorem onto : Function.Surjective q := by
  intro z
  refine Quotient.inductionOn z ?_
  intro H
  obtain ⟨B,h⟩ := reading H
  exact ⟨point B,q_read h⟩

theorem same (x y : Config) : q x = q y ↔ ∃ g, act g x = y := by
  obtain ⟨B,rfl⟩ := point_onto x
  obtain ⟨C,rfl⟩ := point_onto y
  exact (tag_eq (realizeChart B) (realizeChart C)).trans
    ((physical_reach (chart_decodes B) (chart_decodes C)).trans (reach_iff B C))

end LegendrePairs.Order25.Lines.Orbit
