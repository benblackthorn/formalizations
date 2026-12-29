module

public import Cyc22EraseLiveSolo

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open Split (tag layer in_layer)

/-- Residue field for the moving fourth-wall analysis. -/
abbrev Key := LiveTwo.K11

/-- Reversal followed by the odd lift of twice the chosen center. -/
@[expose] def rev (c : Key) : Gate.Step := (⟨-1,-1,by simp,by simp⟩,tag true ((2:Key)*c))

theorem reflect_tag (b : Bool) (c : Key) (x : Key) :
    Gate.act (rev c) (tag b x) = tag (!b) ((2:Key)*c-x) := by
  have read : ∀ (u v : Key),
      (-1 : G) * tag b v + tag true ((2:Key)*u) = tag (!b) ((2:Key)*u-v) := by
    cases b <;> decide
  exact read c x

theorem centred_veto {q : ℂ} {X Y : Finset G} (hq : IsPrimitiveRoot q 22)
    (src : Live q X Y) (r : Bool) (c : Key)
    (inside : c ∈ layer X r) (outside : c ∉ layer X (!r))
    (paired : ∀ (b : Bool) (x : Key), x ≠ c → x ∈ layer X b → 2*c-x ∈ layer X (!b)) :
    False := by
  refine affine_veto hq src (rev c) (tag r c) ?_
  have e : 2*c-c = c := by rw [two_mul, add_sub_cancel_right]
  intro i
  constructor
  · rintro ⟨selected,lost⟩
    obtain ⟨⟨b,x⟩,rfl⟩ := Split.address.surjective i
    change tag b x ∈ X at selected
    change Gate.act (rev c) (tag b x) ∉ X at lost
    change tag b x = tag r c
    erw [reflect_tag] at lost
    have h := (in_layer X b x).mpr selected
    by_cases hit : x = c
    · subst x
      rcases (show b = r ∨ b = !r by cases b <;> cases r <;> decide) with same | other
      · rw [same]
      · rw [other] at h
        exact (outside h).elim
    exact (lost ((in_layer X (!b) _).mp (paired b x hit h))).elim
  · rintro rfl
    erw [reflect_tag, e, ← in_layer, ← in_layer]
    exact ⟨inside,outside⟩

theorem half_veto {q : ℂ} {X Y : Finset G} (hq : IsPrimitiveRoot q 22)
    (src : Live q X Y) (r : Bool) (c : Key) (m : Finset Key)
    (other : layer X (!r) = m) (long : layer X r = mᶜ)
    (miss : c ∉ m) (flip : ∀ x, x ≠ c → (2*c-x ∈ m ↔ x ∉ m)) :
    False := by
  apply centred_veto hq src r c
  · erw [long, Finset.mem_compl]
    exact miss
  · rw [other]
    exact miss
  · intro b x ne h
    rcases (show b = r ∨ b = !r by cases b <;> cases r <;> decide) with same | alt
    · erw [same, long, Finset.mem_compl] at h
      rw [same, other]
      exact (flip x ne).mpr h
    · rw [alt, other] at h
      have rr : (!(!r)) = r := by cases r <;> rfl
      erw [alt, rr, long, Finset.mem_compl]
      exact fun m' => (flip x ne).mp m' h

theorem half_keys {q : ℂ} {X Y : Finset G} (hq : IsPrimitiveRoot q 22)
    (src : Live q X Y) (r : Bool) (long : layer X r = (layer X (!r))ᶜ)
    (shape : layer X (!r) = ({1,3,4,5,9} : Finset Key) ∨
      layer X (!r) = ({2,6,7,8,10} : Finset Key)) : False := by
  apply half_veto hq src r 0 (layer X (!r)) rfl long
  · rcases shape with eq | eq <;> rw [eq] <;> decide
  · rcases shape with eq | eq <;> rw [eq] <;> decide

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
