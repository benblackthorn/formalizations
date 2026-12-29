module

public import RFT41C14ChirpRing
public import RFT41C14LabelledPower

public section

/- Delete X₀, not Y₀. The retained variables are Xᵢ for i ≠ 0
   followed by all time and frequency inverses in their original order. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Chirp.Isolate.Trim
open RF.T41.RootSlots
open CyclicLocalizationFragment.LogChart

/-- Time variables away from zero and all inverse variables. -/
abbrev Variables := Rest (0 : Key) ⊕ Site
/-- All inverse tests and the tangent tests away from zero. -/
abbrev Tests := Site ⊕ Rest (0 : Key)

/-- Position of each retained variable among the full set of slots. -/
@[expose] def retain : Variables → Slot
  | .inl i => .inl i.val
  | .inr s => .inr s

/-- Full-system row addressed by each reduced test. -/
@[expose] def address41 : Tests → Row keep
  | .inl (.inl i) => .time i
  | .inl (.inr j) => .freq j
  | .inr i => .deriv ⟨i.val,i.property⟩

variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- Restore the initial time variable with value one. -/
abbrev put (z : Chart14 R) : Slot → R := plug (0 : Key) z

omit [Algebra ℂ R] in
theorem retain_put (z : Chart14 R) : put z ∘ retain = z := by
  funext i
  rcases i with i | s
  · simp only [Function.comp_apply,retain,put,plug,dite_eq_right i.property]
  · rfl

omit [Algebra ℂ R] in
theorem put_retain (z : Slot → R) (h : z (.inl 0) = 1) :
    put (z ∘ retain) = z := by
  funext i
  rcases i with i | s
  · by_cases u : i=0
    · subst i
      simp only [put,plug,dite_true,h]
    · simp only [put,plug,dite_eq_right u,Function.comp_apply,retain]
  · rfl

theorem put_map (φ : R →ₐ[ℂ] S) (z : Chart14 R) :
    φ ∘ put z = put (φ ∘ z) := by
  funext i
  rcases i with i | s
  · by_cases u : i=0
    · simp only [Function.comp_apply,put,plug,dite_eq_left u,map_one]
    · simp only [Function.comp_apply,put,plug,dite_eq_right u]
  · rfl

/-- Evaluate a reduced test after inserting the normalized coordinate. -/
@[expose] def test (q : ℂ) (z : Chart14 R) (k : Tests) : R :=
  rows q (put z) (address41 k)

theorem test_map (q : ℂ) (φ : R →ₐ[ℂ] S) (z : Chart14 R) (k : Tests) :
    φ (test q z k) = test q (φ ∘ z) k := by
  rw [test,rows_map,put_map,test]

theorem test_iff (q : ℂ) (z : Chart14 R) :
    (∀ k : Tests, test q z k = 0) ↔ ∀ r : Row keep, rows q (put z) r = 0 := by
  constructor
  · intro h r
    cases r with
    | anchor =>
      change put z (.inl 0) - 1 = 0
      rw [put,plug,dite_eq_left rfl,sub_self]
    | time i => exact h (.inl (.inl i))
    | freq j => exact h (.inl (.inr j))
    | deriv i => exact h (.inr ⟨i.val,i.property⟩)
  · exact fun h k => h (address41 k)

theorem test_on_slot (q : ℂ) (k : Tests) : test q (slot q ∘ retain) k = 0 := by
  have h : slot q (.inl 0) = 1 := (universal q).anchor
  rw [test,put_retain (slot q) h]
  exact Isolate.equations.mp (universal q) (address41 k)

end RF.T41.Fourteen.PhysicalLength.Chirp.Isolate.Trim
