module

public import Order25GapPairGeneralPacket
public import Order25GapPairLapRank
import Order25LinesEntries
import Order25GapPairTriangles

public section

/- Only the actual one-clock equations are used for the upper bound. The same
   rational pure subspace survives every direction tuple. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_zero tone_unit)
open Strips (tap tap_iff inspect linear_bound)
open scoped ComplexConjugate

/-- The primary tangent space in Fourier coordinates for the chosen directions and offset. -/
abbrev Rayspace (P : Rays) (T : PhaseTable) :=
  packet (tangent (RingHom.id ℂ) (H P T))

variable {P : Rays} {T : PhaseTable} {K : Type} [Field K] [Algebra K ℂ]

theorem ordered_test (P : Rays) (T : PhaseTable) (X : Motion K) :
    Matrix.of X ∈ eqs (algebraMap K ℂ) (H P T) ↔ Paths P T (inspect X) := by
  obtain ⟨gr,gc⟩ := sound P T
  have flat (i j : Axis) : H P T i j * conj (H P T i j) = 1 :=
    tone_unit (letter P T i j)
  unfold Strips.inspect
  rw [eqs_iff_rows,← actual]
  let Y := extend (algebraMap K ℂ) (Matrix.of X)
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    exact congrFun ((act_row (H P T) Y i).trans
      ((congrArg (restore (H P T) i) (h i).symm).trans (restore_coeff _ gc flat i _))) j
  · intro h i
    have e := congrArg (fun Z : V => Z i) h
    change actOn (H P T) Y i = Y i at e
    rw [act_row] at e
    exact (congrArg (coeff (H P T) i) e.symm).trans (coeff_restore _ gr flat i _)

theorem paths_iff (P : Rays) (T : PhaseTable) (x : Modes) :
    x ∈ Rayspace P T ↔ Paths P T x := by
  have h := ordered_test P T (fun i j => unpack x i j)
  change unpack x ∈ eqs (RingHom.id ℂ) (H P T) ↔ Paths P T (pack (unpack x)) at h
  rw [pack_unpack] at h
  exact h

theorem real_size (P : Rays) (T : PhaseTable) :
    defect ℝ phase (letter P T) + 49 = Module.finrank ℂ ↥(Rayspace P T) := by
  rw [← Strips.cost_at_origin ℝ _ (sound P T).1]
  exact (real_dimension (H P T)).trans
    (representation (tangent (RingHom.id ℂ) (H P T))).finrank_eq.symm

theorem stable_axes (P : Rays) (T : PhaseTable) (f : Pure → ℂ) :
    Paths P T (assemble f 0) := by
  rintro ⟨s,k⟩ ⟨t,l⟩
  have h (j : F) (ne : t ≠ s) : P j t - P j s ≠ 0 :=
    sub_ne_zero.mpr (fun e => ne ((P j).injective e))
  by_cases e : t=s
  · subst t
    by_cases he : l=k
    · subst l
      simp [startRay,endRay,toll,tone_zero]
    · simp [startRay,endRay,toll,tone_zero,assemble,sub_ne_zero.mpr he]
  · by_cases he : l=k
    · subst l
      simp [startRay,endRay,toll,tone_zero,assemble,h k e]
    · simp [startRay,endRay,assemble,h k e,h l e,sub_ne_zero.mpr he]

theorem retains (P : Rays) (T : PhaseTable) (c : Axis) :
    velocities ℚ phase witness c ⊆ velocities ℚ phase (letter P T) c := by
  intro X h
  obtain ⟨hx,hr,hc⟩ := (Strips.witness_marks c X).mp h
  have e := assemble_read ((every_edges true _).mp hx 1 one_ne_zero)
  rw [mixed_zero hx] at e
  have h' := stable_axes P T (pureRead (inspect X))
  rw [e] at h'
  exact (Strips.velocity_iff ℚ (letter P T) c X).mpr
    ⟨(ordered_test P T X).mpr h',hc,hr⟩

theorem rational_floor (P : Rays) (T : PhaseTable) :
    16 ≤ defect ℚ phase (letter P T) := by
  rw [← named_values.2.2.2.1]
  have incl := retains P T (0,0)
  rw [tap_iff,tap_iff] at incl
  unfold defect
  rw [tap_iff,tap_iff,Submodule.span_eq,Submodule.span_eq]
  let f : ↥(tap ℚ witness (0,0)) →ₗ[ℚ] ↥(tap ℚ (letter P T) (0,0)) :=
    { toFun := fun x => ⟨x.val,incl x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply linear_bound f
  intro x y e
  have eq := congrArg Subtype.val e
  exact Subtype.ext eq

theorem high_real {P : Rays} {T : PhaseTable} (h : 48 ≤ signed phase (letter P T)) :
    113 ≤ Module.finrank ℂ ↥(Rayspace P T) := by
  have q := rational_floor P T
  rw [← real_size]
  unfold signed at h
  omega

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General
end
