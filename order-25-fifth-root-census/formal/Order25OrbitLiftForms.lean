module

public import Order25OrbitAffinePositive
public import Order25OrbitAffineRanks
import Order25OrbitAffineGram

public section

/- Witness-level lift. No count is used, even in the translation case:
   the extra right pullback fixes the unequal degree-(2,3)/(3,2) terms. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
namespace Symmetric
open TransposeJoin
open Affine.Positive

/-- The grid represents the class by a symmetric Butson table with both translations. -/
@[expose]
def Represents (q : OriginalClasses) (b : Grid) : Prop :=
  tag (array b)=q ∧ Butson (array b) ∧
  HasTranslation (array b) ∧ HasColumn (array b) ∧
  T (array b)=array b ∧
  ∀ i j : Site, value (array b) i j=value (array b) j i

theorem material {x b : Grid} (sameTag : cl b=cl x) (s : tr b=b) :
    Represents (tag (array x)) b := by
  have h : T (array b)=array b := (transposed b).trans (congrArg array s)
  obtain ⟨g,r,c⟩ := (covered_iff fifth (array b)).mp ⟨b,rfl⟩
  refine ⟨(grid_tag b x).mpr sameTag,(butson_iff _).mpr g,r,c,h,?_⟩
  intro i j
  exact congrArg phase (congrFun (congrFun h j) i)

theorem right_class (p y : Five) (hp : p≠0) (b : Grid) :
    cl (right p y b)=cl b := by
  have h := within ((⟨1,by decide⟩,0),(⟨p,hp⟩,y)) b
  change cl (left 1 0 (right p y b))=cl b at h
  rw [left,J,right_id,tr_tr] at h
  exact h

theorem identity_form (v : Triple × Triple) :
    Represents (tag (array (identityGrid v))) (identityGrid v) :=
  material rfl rfl

theorem reflection_form (v : Triple) :
    Represents (tag (array (reflectionGrid v))) (reflectionGrid v) :=
  material rfl rfl

theorem fourth_form (v : Five) :
    Represents (tag (array (fourthGrid v))) (fourthGrid v) :=
  material rfl rfl

theorem translate_form (v : Five × Five) :
    Represents (tag (array (translationGrid v))) (right 1 2 (translationGrid v)) := by
  apply material (right_class 1 2 (by decide) (translationGrid v))
  have off := (show ∀ d : Five, -d+4*2*(2*d)=d+3*2*(-d) by decide) v.2
  simp only [tr,right,shift,translationGrid,one_pow,one_mul,mul_zero,add_zero,off]

/-- The unshifted representative is not automatically symmetric. -/
theorem translate_adverse :
    T (array (translationGrid (0,1))) ≠ array (translationGrid (0,1)) := by
  intro h
  have cell := congrFun (congrFun h (1,0)) (2,0)
  exact (show T (array (translationGrid (0,1))) (1,0) (2,0) ≠
    array (translationGrid (0,1)) (1,0) (2,0) by decide) cell

end Symmetric
end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
