module

public import Order25FifthProfileStatement
public import Order25SpectrumStatement
import Order25FifthIntersectionSolution
import Order25FifthProfileNormal
import Order25FifthProfileClassification
import Order25SpectrumSolution
import Order25GapPairRigidResult
import Order25GapPairLiteralSolution

public section

/- Concrete instances on the original 25 labels, not a second class relation. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.PrintedWitnesses

open LegendrePairs.Order25.Lines (tone tone_add tone_inj tone_unit)
open ProfileData (Offsets Actor panel plain entry move pull page)
open GapData (F witness mate defect)
open SixTables (member)

/-- A row-only phase offset equal to the row coordinate in every fibre. -/
def tilt : Offsets := fun s _ => s

/-- The source is nonsymmetric. The returned symmetric board is in its ordinary class. -/
theorem same_class :
    panel plain tilt (1,0) (0,0) ≠ panel plain tilt (0,0) (1,0) ∧
    stationary (panel plain tilt) ∧
    ∃ K : Square, eligible K ∧ ordinary (panel plain tilt) K ∧
      (∀ i j : Axis, K i j = K j i) := by
  let H := panel plain tilt
  have h : row H := ProfileData.all_panels plain tilt
  have ok : eligible H := ⟨h.1,Or.inl h.2⟩
  have h₀ := ProfileData.all_panels plain 0
  have ok₀ : eligible (panel plain 0) := ⟨h₀.1,Or.inl h₀.2⟩
  have dropRow : ordinary H (panel plain 0) := by
    refine ⟨Equiv.refl Axis,Equiv.refl Axis,fun i => tone (-i.1),fun _ => tone 0,
      fun _ => tone_unit _,fun _ => tone_unit _,?_⟩
    intro i j
    change tone (i.2*j.1 + i.1*j.2 + 0) =
      tone (i.2*j.1 + i.1*j.2 + i.1) * tone (-i.1) * tone 0
    rw [← tone_add,← tone_add]
    exact congrArg tone (by ring)
  have flip (i j : Axis) : panel plain 0 i j = panel plain 0 j i := by
    change tone (i.2*j.1 + i.1*j.2 + 0) = tone (j.2*i.1 + j.1*i.2 + 0)
    exact congrArg tone (by ring)
  obtain ⟨_,_,_,_,_,_,_,symm⟩ := Intersection.census_with_converse
  have fixed : stationary H := ⟨ok,(symm H ok).mpr ⟨panel plain 0,ok₀,dropRow,flip⟩⟩
  obtain ⟨_,_,_,_,_,_,_,realize⟩ := Intersection.answer
  refine ⟨?_,fixed,realize H fixed⟩
  intro e
  change tone (entry plain tilt (1,0) (0,0)) = tone (entry plain tilt (0,0) (1,0)) at e
  exact (show entry plain tilt (1,0) (0,0) ≠ entry plain tilt (0,0) (1,0) by decide) (tone_inj e)

/-- The phase offset supported at row one and fibre two with value one. -/
def spike : Offsets := fun s k => if s = 1 ∧ k = 2 then 1 else 0

/-- The point mass at (1,2) gives an asymmetric matrix with translations on both axes and an
ordinary panel representative. -/
theorem arms :
    panel plain spike (1,0) (2,0) ≠ panel plain spike (2,0) (1,0) ∧
    translates (panel plain spike) ∧ translates (turn (panel plain spike)) ∧
    ∃ π D, ordinary (panel plain spike) (panel π D) := by
  have h := ProfileData.all_panels plain spike
  obtain ⟨π,D,d⟩ := ProfileData.normal_with_decoder.2 (panel plain spike) h.1 h.2
  have first := (ProfileData.placed (σ := π) (E := D) d).mpr (ProfileData.self π D)
  have back := (ProfileData.placed (σ := plain) (E := spike) d).mpr
    (ProfileData.reverse first)
  have a := (ProfileData.normal_form (panel plain spike) h.1).2.mpr ⟨spike,back⟩
  refine ⟨?_,a.1,a.2,π,D,first⟩
  intro e
  change tone (entry plain spike (1,0) (2,0)) = tone (entry plain spike (2,0) (1,0)) at e
  exact (show entry plain spike (1,0) (2,0) ≠ entry plain spike (2,0) (1,0) by decide)
    (tone_inj e)

/-- The row permutation that adds one modulo five. -/
def shift : Equiv.Perm F where
  toFun s := s + 1
  invFun s := s - 1
  left_inv s := by ring
  right_inv s := by ring

/-- Translate the row label by one and the fibre label by two. -/
def actor : Actor := (shift,⟨1,by decide⟩,2)

private def second (D : Offsets) (s : F) : F := D s 1 - 2*D s 2 + D s 3

private def stencil (D : Offsets) : F := second D 0 - 2*second D 1 + second D 2

/-- A forward move changes the origin. The source offset is not the zero page. -/
theorem fixed_offset :
    (pull actor plain 0) 0 ≠ (plain 0) 0 ∧ move actor spike 0 0 = 1 ∧ spike 0 0 = 0 ∧
    page plain 0 ≠ page plain spike ∧
      ∃ E, ordinary (panel plain spike) (panel (pull actor plain) E) := by
  have a : ProfileData.sameProfile plain (pull actor plain) := by
    refine ⟨actor,fun _ => 1,fun _ => 0,fun _ => by exact (show (1 : F) ≠ 0 by decide),?_⟩
    intro k s
    rw [one_mul,add_zero]
  have m := (ProfileData.profiles_with_membership.1.1 plain (pull actor plain) spike).mp a
  refine ⟨by decide,by decide,by decide,?_,m⟩
  intro h
  obtain ⟨f,g,j,l,e⟩ := (ProfileData.profiles.2.1 plain 0 spike).mp h
  have ep (s k : F) : spike s k = f s + g k + k*j s + s*l k := by
    have eq := e s k
    change spike s k = 0 + (f s + g k + k*j s + s*l k) at eq
    exact eq.trans (zero_add _)
  have kill : stencil spike = 0 := by
    unfold stencil second
    simp only [ep]
    ring
  exact (show stencil spike ≠ 0 by decide) kill

/-- The two crossed slots stay distinct until transpose; 011 is the final slot. -/
theorem crossed :
    member 3 (1,0) (2,0) = 4 ∧ member 4 (1,0) (2,0) = 3 ∧
    member 5 (1,0) (1,0) = 2 ∧ defect ℚ (member 5) = 20 ∧
    Spectra.spectral (member 3) ∧ Spectra.spectral (member 4) ∧
    ¬ GapData.ordinaryEquiv (member 3) (member 4) ∧ Spectra.join (member 3) (member 4) := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,relation⟩,_,_⟩ := Spectra.classes_with_crossed_transpose
  have k := relation 3 4
  have r := Spectra.answer.2.2.1
  exact ⟨by decide,by decide,by decide,(r 5).2.2,(r 3).1,(r 4).1,
    fun h => (show (3 : Fin 6) ≠ 4 by decide) (k.1.mp h),k.2.mpr (by decide)⟩

theorem unmerged_refuted :
    ¬ (∀ n m : Fin 6, Spectra.join (member n) (member m) ↔ n=m) := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,link⟩ := crossed
  exact (show (3 : Fin 6) ≠ 4 by decide) ((h 3 4).mp link)

/-- Same exceptional fibre on both boards, unequal offsets, matched unit labels. -/
theorem fixed_pair :
    witness (3,0) (4,1) = 4 ∧ mate (4,0) (4,1) = 3 ∧
    witness (2,0) (2,0) = 4 ∧ mate (2,0) (2,0) = 0 ∧
    GapData.domain witness ∧ GapData.domain mate ∧ GapData.locus witness ∧
    defect ℚ witness = 16 ∧ defect ℚ mate = 40 ∧ GapData.signed mate = 24 ∧
    (∀ w : Fˣ, (GapData.angular witness w).charpoly =
      (GapData.angular mate w).charpoly) := by
  obtain ⟨_,_,_,s,_,r',q,q',_⟩ := GapPair.Projected.Counts.gap_and_counts
  obtain ⟨_,hw,hm,_,_,_,_,_,spec,att,_⟩ := GapSolution.offFourierGap
  have gap : GapData.signed mate = 24 :=
    (congrArg₂ (fun x y : ℕ => (x : ℤ) - (y : ℤ)) r' q').trans (by decide)
  exact ⟨by decide,by decide,by decide,by decide,hw,hm,(att witness hw).mp s,q,q',gap,spec⟩

theorem swapped_refuted :
    ¬ (defect ℚ witness = 40 ∧ defect ℚ mate = 16) := by
  rintro ⟨bad,_⟩
  obtain ⟨_,_,_,_,_,_,_,good,_⟩ := fixed_pair
  exact (show (16 : ℕ) ≠ 40 by decide) (good.symm.trans bad)

/- Full altered right-hand sides. Each answer below negates the whole variant. -/

/-- All seven counts are left untouched; the class, not each board, is symmetric. -/
theorem same_board_refuted : ¬ (
    Nat.card (Catalogue row ordinaryCell) = 284041 ∧
    Nat.card (Catalogue column ordinaryCell) = 284041 ∧
    Nat.card (Catalogue both ordinaryCell) = 5536 ∧
    Nat.card (Catalogue eligible ordinaryCell) = 562546 ∧
    Nat.card (Catalogue eligible enlargedCell) = 281683 ∧
    Nat.card (Catalogue both enlargedCell) = 3178 ∧
    Nat.card (Catalogue stationary ordinaryCell) = 820 ∧
    ∀ H : Square, stationary H →
      ∃ K : Square, eligible K ∧ H = K ∧ ∀ i j, K i j = K j i) := by
  rintro ⟨_,_,_,_,_,_,_,symmetric⟩
  obtain ⟨ne,ok,_⟩ := same_class
  obtain ⟨K,_,e,h⟩ := symmetric (panel plain tilt) ok
  rw [← e] at h
  exact ne (h (1,0) (0,0))

private theorem twice : ∀ s k : F,
    GapData.specialLabel (GapData.specialLabel s k) k = s := by decide

private def swapAtFour (k : F) : Equiv.Perm F where
  toFun s := GapData.specialLabel s k
  invFun s := GapData.specialLabel s k
  left_inv s := twice s k
  right_inv s := twice s k

/-- A genuine row chart need not have identity directions. Use the named mate. -/
theorem plain_refuted : ¬ (
    ∀ H : Square, butson H →
      (translates H ↔ ∃ π D, ordinary H (panel π D) ∧ π = plain) ∧
      (translates H ∧ translates (turn H) ↔ ∃ D, ordinary H (panel plain D))) := by
  intro law
  have iden : panel swapAtFour 0 = GapData.entries mate := rfl
  have rowMate : row (GapData.entries mate) := by
    rw [← iden]
    exact ProfileData.all_panels swapAtFour 0
  obtain ⟨π,D,e,p⟩ := (law _ rowMate.1).1.mp rowMate.2
  rw [p,← iden] at e
  obtain ⟨g,a,c,nz,hg⟩ :=
    (ProfileData.individual plain swapAtFour D).mpr ⟨0,ProfileData.reverse e⟩
  let d := a 0 * c 4 - a 4 * c 0
  have aff (s : F) : a 0 * GapData.specialLabel s 4 = a 4 * s + d := by
    have e₀ : s = a 0 * g.1 s + c 0 := hg 0 s
    have e₄ : GapData.specialLabel s 4 = a 4 * g.1 s + c 4 := hg 4 s
    calc
      _ = a 0 * (a 4 * g.1 s + c 4) := congrArg (fun x => a 0 * x) e₄
      _ = a 4 * (a 0 * g.1 s + c 0) + d := by unfold d; ring
      _ = _ := congrArg (fun x => a 4 * x + d) e₀.symm
  have atZero : a 0 * 0 = a 4 * 0 + d := aff 0
  have dz : d = 0 := by simpa only [mul_zero,zero_add] using atZero.symm
  have atOne : a 0 * 1 = a 4 * 1 + d := aff 1
  have same : a 0 = a 4 := by simpa only [mul_one,dz,add_zero] using atOne
  have atThree : a 0 * 4 = a 4 * 3 + d := aff 3
  rw [← same,dz,add_zero] at atThree
  refine nz 0 ?_
  calc
    _ = a 0 * 4 - a 0 * 3 := by ring
    _ = 0 := sub_eq_zero.mpr atThree

open ProfileData (sameProfile strip stabilizes Phases)

private def lastOffset : Offsets := fun s k => s^2 * k^2 * (0 + 1*s + 1*k)

/-- On the literal 011 board a stabilizing actor changes the phase page. -/
theorem pages_refuted : ¬ (
    (∀ π σ D, sameProfile π σ ↔ ∃ E, ordinary (panel π D) (panel σ E)) ∧
    (∀ π D E, page π D = page π E ↔ strip π D E) ∧
    (∀ π g, stabilizes π g →
       ∃ f : Phases π ≃ Phases π, ∀ D, f (page π D) = page π (move g D)) ∧
    ∀ π D E, ordinary (panel π D) (panel π E) ↔ page π D = page π E) := by
  rintro ⟨_,_,_,bad⟩
  have original : panel plain lastOffset = GapData.entries (member 5) := rfl
  let E := move actor lastOffset
  have a : stabilizes plain actor := by
    refine ⟨fun _ => 1,fun _ => -1,fun _ => by exact (show (1 : F) ≠ 0 by decide),?_⟩
    intro k s
    change s = 1 * (s + 1) + (-1)
    ring
  have hit : ordinary (GapData.entries (member 5)) (panel plain E) := by
    rw [← original]
    exact (ProfileData.membership plain lastOffset E).mp ⟨actor,a,rfl⟩
  rw [← original] at hit
  have eq := (bad plain lastOffset E).mp hit
  obtain ⟨f,g,j,l,e⟩ := (ProfileData.profiles.2.1 plain lastOffset E).mp eq
  have ep (s k : F) : E s k = lastOffset s k + (f s + g k + k*j s + s*l k) := e s k
  have same : stencil E = stencil lastOffset := by
    unfold stencil second
    simp only [ep]
    ring
  have old : stencil lastOffset = 1 := by decide
  have moved : stencil E = 2 := by
    exact (show stencil (move actor lastOffset) = 2 by decide)
  exact (show (2 : F) ≠ 1 by decide) (moved.symm.trans (same.trans old))

open GapData (EMatrix ordinaryEquiv angular fourier signed domain values locus extended)
open Spectra (count spectral best scope rationalAt join gaps wins)

theorem six_after_transpose_refuted : ¬ (
    count spectral ordinaryEquiv = 6 ∧
    (∀ A : EMatrix, scope A → ((angular A 1).charpoly = fourier ↔
         ∃ n : Fin 6, ordinaryEquiv A (member n))) ∧
    (∀ n : Fin 6, spectral (member n) ∧
        defect ℝ (member n) = 96 ∧ defect ℚ (member n) = rationalAt n) ∧
    (∀ A : EMatrix, scope A → ∀ n : Fin 6, ordinaryEquiv A (member n) →
        defect ℝ A = 96 ∧ defect ℚ A = rationalAt n) ∧
    IsGreatest gaps 80 ∧
    count best ordinaryEquiv = 4 ∧
    count spectral join = 5 ∧ count best join = 3 ∧
    (∀ A : EMatrix, scope A → (signed A = 80 ↔
         ∃ n : Fin 6, wins n ∧ ordinaryEquiv A (member n))) ∧
    ∀ n m : Fin 6, (ordinaryEquiv (member n) (member m) ↔ n=m) ∧
      (join (member n) (member m) ↔ n=m)) := by
  rintro ⟨_,_,_,_,_,_,_,_,_,links⟩
  exact unmerged_refuted (fun n m => (links n m).2)

theorem reversed_pair_refuted : ¬ (
    IsGreatest values 48 ∧ domain witness ∧ domain mate ∧
    signed witness = 48 ∧ defect ℝ witness = 64 ∧ defect ℝ mate = 64 ∧
    defect ℚ witness = 40 ∧ defect ℚ mate = 16 ∧
    (∀ w : Fˣ, (angular witness w).charpoly = (angular mate w).charpoly) ∧
    (∀ A : EMatrix, domain A → (signed A = 48 ↔ locus A)) ∧
    Nat.card (Quot GapData.ordinary) = 26 ∧ Nat.card (Quot extended) = 13) := by
  rintro ⟨_,_,_,_,_,_,a,b,_⟩
  exact swapped_refuted ⟨a,b⟩

end LegendrePairs.Order25.FifthCensus.PrintedWitnesses
end
