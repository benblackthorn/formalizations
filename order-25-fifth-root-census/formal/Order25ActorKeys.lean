module

public import Order25ActorBridge
public import Order25CycleMass
import Order25ActorIdentity

/-! Add the fixed counts over cycle layouts and compute the identity contribution. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.CountAct
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Module
open scoped Classical
open LegendrePairs.Order25.Lines.Orbit (clock Stable mass)

variable {ι : Type} (T : Cycles.Chart ι) (e : F)

/-- The affine map on fibres with slope given by the cycle chart and offset e. -/
@[expose]
def dilation : Aff :=
  (⟨T.q,(by decide : ∀ x : F, x=4 ∨ x=2 ∨ x=3 → x ≠ 0) T.q T.slope⟩,e)

theorem clock_dilate (k : F) :
    clock (idle,dilation T e) k = Cycles.step T (Cycles.centre T e) k :=
  (Cycles.affine T e k).symm

/-- With rows fixed, choose a single direction for each cycle of the affine fibre map. -/
def keys : (ι → Line) ≃ Chosen (idle,dilation T e) :=
  (Cycles.layouts T (Cycles.centre T e)).trans
    (labels (idle,dilation T e) (fun L => ∀ k,
      L (Cycles.step T (Cycles.centre T e) k) = L k) (by
        intro L
        rw [idle_iff]
        simp only [clock_dilate]))

theorem one_layout (L : ι → Line) :
    mass (idle,dilation T e) (keys T e L).val =
      5 ^ finrank F ↥(Cycles.Fixed T (Cycles.centre T e) L) := by
  let c := Cycles.centre T e
  let p := Cycles.expand T c L
  have ok : ∀ d, d ∈ Offsets.Gauge p → Cycles.rekey T c d ∈ Offsets.Gauge p :=
    fun _ hd => Cycles.stable T c L hd
  have h (d : F → W) (k s : F) :
      (Cycles.rekey T c d k).val s =
        (d (clock (idle,dilation T e) k)).val (idle s) := by
    rw [clock_dilate]; rfl
  exact at_origin (idle,dilation T e) p (Cycles.rekey T c) ok rfl h

theorem cycle_score [Fintype ι] [DecidableEq ι] (o : ι) :
    score (idle,dilation T e) = Cycles.mass T (Cycles.centre T e) o := by
  rw [via (idle,dilation T e) (keys T e)
      (fun L => 5 ^ finrank F ↥(Cycles.Fixed T (Cycles.centre T e) L)) (one_layout T e),
    split_sum (fun L => Cycles.Same L o)]; rfl

/-- Fixed configuration counts for unchanged rows, by fibre slope and translation. -/
@[expose]
def idleCost (a : Aff) : ℕ :=
  if a.1.val=1 then (if a.2=0 then 665625000 else 750)
  else if a.1.val=4 then 750000 else 1500

/-- Each original key actor separately, positive pullback q*k+e. -/
theorem identity (a : Aff) : score (idle,a) = idleCost a := by
  rcases a with ⟨⟨q,hq⟩,b⟩
  change score (idle,(⟨q,hq⟩,b)) =
    if q=1 then (if b=0 then 665625000 else 750) else if q=4 then 750000 else 1500
  have keys4 : ∀ u : F, u ≠ 0 → u=1 ∨ u=4 ∨ u=2 ∨ u=3 := by decide
  rcases keys4 q hq with h|h|h|h <;> subst q
  · rw [ite_eq_left rfl]
    by_cases z : b=0
    · rw [ite_eq_left z,z]
      exact zero_score
    · rw [ite_eq_right z]
      exact moved_score b z
  · rw [ite_eq_right (by decide : (4:F) ≠ 1),ite_eq_left rfl]
    exact (cycle_score Cycles.half b 0).trans (Cycles.original_keys b).1.2
  · rw [ite_eq_right (by decide : (2:F) ≠ 1),ite_eq_right (by decide : (2:F) ≠ 4)]
    exact (cycle_score Cycles.double b 0).trans (Cycles.original_keys b).2.1.2
  · rw [ite_eq_right (by decide : (3:F) ≠ 1),ite_eq_right (by decide : (3:F) ≠ 4)]
    exact (cycle_score Cycles.triple b 0).trans (Cycles.original_keys b).2.2.2

end Order25.RowIncidence.Geometry.CountAct
