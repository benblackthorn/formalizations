module

public import Order25GapPairLapRank
public import Order25GapPairRoll
import Order25GapPairRanks
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- Support is nonlinear; only the original complex samples are used
   for the linear injection. The companion support argument proves its kernel. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical
open LegendrePairs.Order25.Lines (tone_zero)

/-- The complex indicator of a nonzero value. -/
def lit (v : ℂ) : ℂ := if v=0 then 0 else 1
/-- Replace each nonzero mode by one to retain only the support. -/
def lamp (x : Modes) : Modes := fun a p => lit (x a p)

theorem dark : lit 0 = 0 := ite_eq_left rfl

theorem dark_iff (v : ℂ) : lit v = 0 ↔ v = 0 := by
  by_cases e : v=0
  · rw [e,dark]
  · simp [lit,e]

theorem unweighted {d : Sheet} {x : Modes} (hx : Visible d 1 x) :
    lamp x ∈ oneClock false := by
  apply (one_edges false _).mpr
  intro a c
  rw [show tilt false = 0 by rfl,mul_zero,zero_mul,neg_zero,tone_zero,one_mul]
  unfold lamp
  rw [hx a c]
  simp only [lit,mul_eq_zero,phase_nz,false_or]

/-- The unmixed samples and the additional samples for the primary mixed cycles. -/
abbrev Samples := (Pure → ℂ) × (Reset.Extra → ℂ)

theorem samples_rank : Module.finrank ℂ Samples = 113 :=
  Reset.oneSamples.finrank_eq.symm.trans Reset.single_size

/-- Restrict a primary solution to the selected unmixed and mixed representatives. -/
@[expose]
def reader (d : Sheet) : ↥(Active d) →ₗ[ℂ] Samples where
  toFun x := (pureRead x.val,Reset.extraRead x.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem detects (d : Sheet) (x : ↥(Active d)) (e : reader d x = 0) : x = 0 := by
  let y : ↥(oneClock false) :=
    ⟨lamp x.val,unweighted ((active_iff d _).mp x.property)⟩
  have zero : Reset.oneSamples y = 0 := by
    rw [Reset.oneSamples_apply]
    apply Prod.ext
    · funext i
      change lit (pureRead x.val i) = 0
      exact (dark_iff _).mpr (congrFun (congrArg Prod.fst e) i)
    · funext j
      change lit (Reset.extraRead x.val j) = 0
      exact (dark_iff _).mpr (congrFun (congrArg Prod.snd e) j)
  have z : y = 0 := Reset.oneSamples.injective (zero.trans (map_zero _).symm)
  apply Subtype.ext
  funext a p
  exact (dark_iff (x.val a p)).mp (congrArg (fun t : ↥(oneClock false) => t.val a p) z)

theorem unique (d : Sheet) : Function.Injective (reader d) := by
  intro x y e
  apply sub_eq_zero.mp
  apply detects
  rw [map_sub,e,sub_self]

theorem real_ceiling (d : Sheet) : defect ℝ phase (matrix d) ≤ 64 := by
  have h := linear_bound (reader d) (unique d)
  rw [samples_rank,← measured] at h
  exact Nat.le_of_add_le_add_right (show defect ℝ phase (matrix d) + 49 ≤ 64 + 49 from h)

/-- Add a common scalar to every mixed sample while retaining the unmixed values. -/
def extraScalar (d : Sheet) : (↥(Active d) × ℂ) →ₗ[ℂ] Samples where
  toFun t := ((reader d t.1).1,fun i => (reader d t.1).2 i + t.2)
  map_add' t u := by
    apply Prod.ext
    · rfl
    · funext i
      change (reader d (t.1+u.1)).2 i + (t.2+u.2) =
        (reader d t.1).2 i + t.2 + ((reader d u.1).2 i + u.2)
      rw [map_add]
      exact add_add_add_comm _ _ _ _
  map_smul' c t := by
    apply Prod.ext
    · rfl
    · funext i
      change (reader d (c • t.1)).2 i + c*t.2 = c*((reader d t.1).2 i + t.2)
      rw [map_smul]
      exact (mul_add _ _ _).symm

theorem enforced (d : Sheet) (h : 113 ≤ Module.finrank ℂ ↥(Active d))
    (j : Reset.Extra) : ∃ x : ↥(Active d), (reader d x).2 j ≠ 0 := by
  by_contra none
  have vanish (x : ↥(Active d)) : (reader d x).2 j = 0 := by
    by_contra nz
    exact none ⟨x,nz⟩
  have inj : Function.Injective (extraScalar d) := by
    rintro ⟨x,a⟩ ⟨y,b⟩ e
    have coord (i : Reset.Extra) : (reader d x).2 i + a = (reader d y).2 i + b :=
      congrFun (congrArg Prod.snd e) i
    have ab := coord j
    rw [vanish,vanish,zero_add,zero_add] at ab
    subst b
    apply Prod.ext
    · have hxy := congrArg Prod.fst e
      exact unique d (Prod.ext hxy (funext fun i => add_right_cancel (coord i)))
    · rfl
  have impossible := linear_bound (extraScalar d) inj
  rw [Module.finrank_prod,CommSemiring.finrank_self,samples_rank] at impossible
  exact Nat.not_succ_le_self _ (le_trans impossible h)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
