module

public import ConductorDescent.Statements.NineteenColumns
import ConductorDescent.Support.Nineteen.CompanionTypes
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Support.Nineteen.ComparisonFormula
import ConductorDescent.SmallNorm.NineteenMoments
import ConductorDescent.SmallNorm.NineteenPunctures
import ConductorDescent.SmallNorm.OddLengths
import ConductorDescent.SmallNorm.BlockLabels

/-!
# The effect of a constant comparison on full and punctured pentagons
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

/-- For a Legendre pair with a row of type 5+7+7, the moment comparison uses
the four-set for full pentagons and its complement for punctured ones. -/
theorem constant_moment_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    VanishingRow k A → ∀ S, DifferenceTriple S →
      (B₂ k S B → (cosets35 B).card ≤ 4 ∧ ConstantMoment B (seventhBag Sᶜ)) ∧
      (B₃ k S B → (cosets35 B).card ≤ 2 ∧ ConstantMoment B (seventhBag S)) := by
  intro k ho least A B pair van S hs
  have l := vanishing_iff.mp van
  have fp : Nat.Prime 5 := by decide
  have sp : Nat.Prime 7 := by decide
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,eq⟩
    rw [ThreePentagons] at eq
    have r : SmallNorm.Three k 5 5 5 (cycleBag 5 a + (cycleBag 5 b + cycleBag 5 c)) :=
      ⟨van.1,a,ha,_,⟨van.1,van.1,b,hb,c,hc,rfl⟩,rfl⟩
    rw [cosets35_eq,constant_iff]
    refine ⟨?_,SmallNorm.four_rectangle ho least size_time pair l r eq⟩
    rw [eq]
    exact SmallNorm.extra_labels (by decide) (r.labels fp fp fp (by decide)
      (by decide) (by decide))
  rintro ⟨c,hc,eq⟩
  rw [punctures_eq] at eq
  rw [cosets35_eq,constant_iff]
  refine ⟨?_,SmallNorm.punctured_rectangle ho least size_time pair l ⟨hs.1,hs.2.1⟩ hc eq⟩
  rw [eq]
  exact (SmallNorm.labels_add _ _ _).trans
    (Nat.add_le_add (SmallNorm.punctured_labels _) (SmallNorm.labels_cycle sp (by decide) _))

theorem constant_moment_at_nineteen_statement : ConstantMomentAtNineteen :=
  constant_moment_at_nineteen

/-- Even without the rest of the pair, the constant moment forces three equal
pentagons in the full case and rules out the three distinct punctured ones. -/
theorem coincident_pentagons_at_nineteen :
  ∀ k : ℕ, Odd k → ∀ S, DifferenceTriple S → ∀ B : Row,
    (ConstantMoment B (seventhBag Sᶜ) → ∀ a ∈ roots k, ∀ b ∈ roots k, ∀ c ∈ roots k,
      ThreePentagons S B a b c → cycleBag 5 a = cycleBag 5 b ∧ cycleBag 5 a = cycleBag 5 c) ∧
    (ConstantMoment B (seventhBag S) → ¬ B₃ k S B) := by
  intro k ho S hs B
  constructor
  · intro law a ha b hb c hc eq
    rw [constant_iff] at law
    rw [ThreePentagons] at eq
    have card : Sᶜ.card = 4 := by rw [Finset.card_compl,Fintype.card_fin,hs.1]
    obtain ⟨F⟩ := (SmallNorm.four_frame hs.complement card).1
    obtain ⟨ab,ac⟩ := SmallNorm.three_equal size_time ho law F ha hb hc eq
    have same {x} (hx : x ∈ roots k) (e : a ^ 5 = x ^ 5) : cycleBag 5 a = cycleBag 5 x :=
      SmallNorm.same_cycle (by decide) (letter_ne_zero ho.pos.ne' ha)
        (letter_ne_zero ho.pos.ne' hx) e
    exact ⟨same hb ab,same hc ac⟩
  rintro law ⟨c,_,eq⟩
  rw [constant_iff] at law
  rw [punctures_eq] at eq
  obtain ⟨F⟩ := SmallNorm.triple_frame (S := S) ⟨hs.1,hs.2.1⟩
  exact SmallNorm.three_punctures size_time law F (SmallNorm.seventh_block _).1
    ((SmallNorm.seventh_card _).trans hs.1) eq

theorem coincident_pentagons_at_nineteen_statement : CoincidentPentagonsAtNineteen :=
  coincident_pentagons_at_nineteen

end ConductorDescent.Statements
