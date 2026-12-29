module

public import Cyc22EraseSplitSample

public section

/- Reorder the two input layers explicitly. If the larger zero
   family is the sum family, negate the short input in BOTH systems. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Lowering
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem minus_wave (q : ℂ) (f : Key → ℂ) (j : Key) :
    shortWave q (-f) j = -shortWave q f j := by
  simp only [shortWave,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem signed_rows (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V) (b : Bool) :
    (∀ j ∈ layer A true, shortWave q (component x b) j -
      shortWave q (component x (!b)) j = 0) ∧
    (∀ j ∈ layer A false, shortWave q (component x b) j +
      shortWave q (component x (!b)) j = 0) := by
  constructor
  · intro j hj
    have hf := hx.2 _ ((in_layer A true j).mp hj)
    rw [physical_split hq] at hf
    have e : shortWave q (component x false) j - shortWave q (component x true) j = 0 := by
      simpa [sub_eq_add_neg] using hf
    cases b
    · exact e
    · exact sub_eq_zero.mpr (sub_eq_zero.mp e).symm
  · intro j hj
    have hf := hx.2 _ ((in_layer A false j).mp hj)
    rw [physical_split hq] at hf
    have e : shortWave q (component x false) j + shortWave q (component x true) j = 0 := by
      simpa using hf
    cases b
    · exact e
    · exact (add_comm _ _).trans e

theorem physical_zero (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (b d : Bool) (S T : Finset Key) (h : T.card ≤ S.card)
    (cu : S.card ≤ (layer A d).card) (cw : T.card ≤ (layer A (!d)).card)
    (fs : ∀ t, t ∉ S → component x b t = 0)
    (gt : ∀ t, t ∉ T → component x (!b) t = 0) : x = 0 := by
  obtain ⟨neg,pos⟩ := signed_rows hq hx b
  have both : component x b = 0 ∧ component x (!b) = 0 := by
    cases d
    · have v := sample_split hq S T (layer A false) (layer A true) h cu cw
        (component x b) (-(component x (!b))) fs
        (by intro i hi; simp only [Pi.neg_apply,gt i hi,neg_zero])
        (by intro j hj; rw [minus_wave,sub_neg_eq_add]; exact pos j hj)
        (by intro j hj; rw [minus_wave,← sub_eq_add_neg]; exact neg j hj)
      exact ⟨v.1,neg_eq_zero.mp v.2⟩
    · exact sample_split hq S T (layer A true) (layer A false) h cu cw
        (component x b) (component x (!b)) fs gt neg pos
  obtain ⟨u,v⟩ := both
  funext i
  change x i = 0
  obtain ⟨⟨c,t⟩,rfl⟩ := address.surjective i
  change x (tag c t) = 0
  cases b <;> cases c
  · exact congrFun u t
  · exact congrFun v t
  · exact congrFun v t
  · exact congrFun u t

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Lowering
end
