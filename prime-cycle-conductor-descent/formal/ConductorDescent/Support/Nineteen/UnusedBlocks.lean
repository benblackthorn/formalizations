module

public import ConductorDescent.Statements.NineteenColumns
import ConductorDescent.Support.Nineteen.ComparisonFormula
import ConductorDescent.SmallNorm.ThreePentagons

/-!
# When a block makes no contribution
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

/-- The other pentagons do not contribute. At the base one can choose inverse
probe letters that also avoid the seven-block of the punctured companion. -/
theorem other_contributions_at_nineteen :
  ∀ D : Multiset ℂ, (∀ z ∈ D, z ∈ roots 7) → ∀ (B : Row) (X : Finset Time),
    (∀ w v : ℂ, w ≠ 0 → v ≠ 0 → w / v ∈ roots 5 →
      (∀ x ∈ X, B x ^ 35 ≠ w ^ 35 ∧ B x ^ 35 ≠ (w⁻¹) ^ 35) →
      ∀ d ∈ roots 7, variation B D X w v d = 0) ∧
    (∀ w v : ℂ, w ≠ 0 → v ≠ 0 → w ^ 7 ≠ 1 → v ^ 7 ≠ 1 →
      (∀ x ∈ X, B x ∈ roots 7) → ∀ d ∈ roots 7, variation B D X w v d = 0) ∧
    ∀ c : ℂ, c ≠ 0 → atSites B X = cycleBag 7 c →
      ∃ w ∈ roots 5, w ≠ 1 ∧ w ^ 7 ≠ c ^ 7 ∧ (w⁻¹) ^ 7 ≠ c ^ 7 ∧
        ∀ d ∈ roots 7, variation B D X w w⁻¹ d = 0 := by
  intro D legal B X
  refine ⟨?_,?_,?_⟩
  · intro w v nw nv ratio outside d hd
    have same : w ^ 35 = v ^ 35 := by
      have h : (w / v) ^ 35 = 1 := letter_of_dvd (by decide) ratio
      rw [div_pow] at h
      exact (div_eq_one_iff_eq (pow_ne_zero _ nv)).mp h
    have same' : (w⁻¹) ^ 35 = (v⁻¹) ^ 35 := by rw [inv_pow,inv_pow,same]
    have letters : AllLetters 35 D := fun z hz => letter_of_dvd (by decide) (legal z hz)
    have root : d ∈ roots 35 := letter_of_dvd (by decide) hd
    have back : d⁻¹ ∈ roots 35 := (invPhase ⟨_,root⟩).2
    have nd := letter_ne_zero (by decide : 35 ≠ 0) root
    have miss (z) (hz : z ∈ X.val.map B) : z ^ 35 ≠ w ^ 35 ∧ z ^ 35 ≠ (w⁻¹) ^ 35 := by
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
      exact outside x hx
    rw [variation_eq,SmallNorm.profile,SmallNorm.strip,SmallNorm.strip,
      SmallNorm.weighted_miss letters nw root nd (fun x h => (miss x h).1),
      SmallNorm.weighted_miss letters nv root nd (fun x h => same ▸ (miss x h).1),
      SmallNorm.weighted_miss letters (inv_ne_zero nv) back (inv_ne_zero nd)
        (fun x h => same' ▸ (miss x h).2),
      SmallNorm.weighted_miss letters (inv_ne_zero nw) back (inv_ne_zero nd)
        (fun x h => (miss x h).2),div_one,mul_one,toAdd_one]
  · intro w v nw nv hw hv letters d hd
    rw [variation_eq,SmallNorm.profile_miss legal nw nv hd,toAdd_one]
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    rw [show B x ^ 7 = 1 from letters x hx,inv_pow,inv_pow]
    exact ⟨hw.symm,hv.symm,(inv_ne_one.mpr hv).symm,(inv_ne_one.mpr hw).symm⟩
  intro c _ eq
  obtain ⟨w,test,hw,out⟩ := SmallNorm.base_probe c
  refine ⟨w,hw,?_,out.2.1,by rw [inv_pow]; exact out.2.2,fun d hd => ?_⟩
  · intro h
    exact test.first (by rw [h,one_pow])
  rw [variation_eq,SmallNorm.profile_miss legal test.left test.right hd,toAdd_one]
  change ∀ x ∈ atSites B X, _
  rw [eq]
  intro z hz
  rw [cycle_power (by decide) hz,inv_inv,inv_pow]
  exact ⟨out.2.1.symm,out.2.2.symm,out.2.1.symm,out.2.2.symm⟩

theorem other_contributions_at_nineteen_statement : OtherContributionsAtNineteen :=
  other_contributions_at_nineteen

end ConductorDescent.Statements
