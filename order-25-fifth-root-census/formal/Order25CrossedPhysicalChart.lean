module

public import Order25OrbitAffineInterpolation
public import Order25PrintedPhaseStatement
public import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Span.Defs

/-! Express the ordered pullback of a labelled matrix in normalized crossed coordinates. -/

public section
noncomputable section
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
namespace Affine.PhysicalCross

open TransposeJoin
open LegendrePairs.Order25.FifthCensus.ProfileData (PhysicalPhaseBoard physicalFourStrips)

/-- Plain phases before quotienting by the affine stabilizer or transposition. -/
abbrev PlainPage := PhysicalPhaseBoard ⧸ physicalFourStrips (fun _ => Equiv.refl Five)

/-- The input is a board X(k,s), not the transposed display D(s,k). -/
abbrev label : PhysicalPhaseBoard →ₗ[Five] PlainPage :=
  (physicalFourStrips (fun _ => Equiv.refl Five)).mkQ

private theorem gauge (X : PhysicalPhaseBoard) :
    X ∈ physicalFourStrips (fun _ => Equiv.refl Five) ↔
      ∃ v : Four, ∀ s k, X (k,s) = strip v s k := by
  unfold physicalFourStrips
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem Y hy =>
      obtain ⟨f,g,j,h,e⟩ := hy
      refine ⟨(f,g,j,h),?_⟩
      intro s k
      change Y (k,s) = f s + g k + j s*k + h k*s
      change ∀ k s, Y (k,s) = f s + g k + k*j s + s*h k at e
      rw [e k s]
      ring
    | zero =>
      exact ⟨(0,0,0,0),by intros; simp [strip]⟩
    | add Y Z _ _ hy hz =>
      obtain ⟨v,hv⟩ := hy
      obtain ⟨w,hw⟩ := hz
      refine ⟨v+w,?_⟩
      intro s k
      change Y (k,s) + Z (k,s) = _
      rw [hv s k,hw s k]
      simp [strip]; ring
    | smul a Y _ hy =>
      obtain ⟨v,hv⟩ := hy
      refine ⟨a • v,?_⟩
      intro s k
      change a * Y (k,s) = _
      rw [hv s k]
      simp [strip,smul_eq_mul]; ring
  · rintro ⟨v,hv⟩
    apply Submodule.subset_span
    refine ⟨v.1,v.2.1,v.2.2.1,v.2.2.2,?_⟩
    intro k s
    change X (k,s) = v.1 s + v.2.1 k + k*v.2.2.1 s + s*v.2.2.2 k
    rw [hv s k]
    unfold strip
    ring

theorem label_eq (X Y : PhysicalPhaseBoard) :
    label X = label Y ↔ ∃ v : Four, ∀ s k, X (k,s) - Y (k,s) = strip v s k := by
  unfold label
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  exact gauge (X-Y)

private def includeFace : Grid →ₗ[Five] PlainPage where
  toFun b := label (fun i => face b i.2 i.1)
  map_add' b d := by
    rw [← map_add]
    apply congrArg label
    funext i
    simp [face,poly]; ring
  map_smul' a b := by
    change label (fun i => face (a • b) i.2 i.1) =
      a • label (fun i => face b i.2 i.1)
    rw [← map_smul]
    apply congrArg label
    funext i
    simp [face,poly,smul_eq_mul]; ring

private theorem include_injective : Function.Injective includeFace := by
  intro b d e
  have eq : label (fun i => face b i.2 i.1) = label (fun i => face d i.2 i.1) := e
  obtain ⟨v,hv⟩ := (label_eq _ _).mp eq
  exact (strip_exact b d).mp ⟨v.1,v.2.1,v.2.2.1,v.2.2.2,hv⟩

private theorem projected_face (D : Surface) :
    label (fun i => D i.2 i.1) = includeFace (grid D) := by
  change label (fun i => D i.2 i.1) = label (fun i => face (grid D) i.2 i.1)
  refine (label_eq _ _).mpr ⟨edges D,?_⟩
  intro s k
  change D s k - face (grid D) s k = _
  rw [surface_decomp D s k]
  ring

private theorem include_surjective : Function.Surjective includeFace := by
  intro q
  obtain ⟨X,rfl⟩ := (physicalFourStrips (fun _ => Equiv.refl Five)).mkQ_surjective q
  let D : Surface := fun s k => X (k,s)
  exact ⟨grid D,(projected_face D).symm⟩

/-- Mixed coefficients, in increasing degree in s and then k, give each page once. -/
def chartLinear : Grid ≃ₗ[Five] PlainPage :=
  LinearEquiv.ofBijective includeFace ⟨include_injective,include_surjective⟩

theorem chart_read (b : Grid) : chartLinear b = label (fun i => face b i.2 i.1) := by
  rfl

/-- All original ordered substitutions, without requiring an orbit representative. -/
theorem ordered_pullback (p y r z : Five) (X : PhysicalPhaseBoard) :
    label (fun i => X (p*i.2+y,r*i.1+z)) =
      chartLinear (crossed p y r z (chartLinear.symm (label X))) := by
  let D : Surface := fun s k => X (k,s)
  have e : label X = chartLinear (grid D) := by
    rw [chart_read]
    exact projected_face D
  rw [e,LinearEquiv.symm_apply_apply,chart_read]
  let d := discarded p y r z (grid D)
  let v := edges D
  let w : Four :=
    (fun s => d.1 s + v.2.1 (p*s+y) + z*v.2.2.2 (p*s+y),
     fun k => d.2.1 k + v.1 (r*k+z) + y*v.2.2.1 (r*k+z),
     fun s => d.2.2.1 s + r*v.2.2.2 (p*s+y),
     fun k => d.2.2.2 k + p*v.2.2.1 (r*k+z))
  refine (label_eq _ _).mpr ⟨w,?_⟩
  intro s k
  change D (r*k+z) (p*s+y) - face (crossed p y r z (grid D)) s k = strip w s k
  rw [surface_decomp D (r*k+z) (p*s+y),projected p y r z (grid D) s k]
  simp only [w,d,v,strip]
  ring

/-- Read the product as β after α; the offset is β.slope * α.offset + β.offset. -/
theorem ordered_product (a b : Aff) (X : PhysicalPhaseBoard) :
    right a.1.val a.2 (chartLinear.symm
      (label (fun i => X (a.1.val*i.2+a.2,b.1.val*i.1+b.2)))) =
      J (post a b).1.val (post a b).2 (right a.1.val a.2 (chartLinear.symm (label X))) := by
  rw [ordered_pullback,LinearEquiv.symm_apply_apply]
  exact normalize_pair a.1.val a.2 b.1.val b.2 _

/-- The normalized crossed action on a raw physical board. -/
theorem action (c : Aff) (X : PhysicalPhaseBoard) :
    label (fun i => X (i.2,c.1.val*i.1+c.2)) =
      chartLinear (J c.1.val c.2 (chartLinear.symm (label X))) := by
  have h (g : Grid) : left 1 0 g = g := by rw [left,J,right_id,tr_tr]
  simpa only [one_mul,add_zero,crossed,h] using ordered_pullback 1 0 c.1.val c.2 X

end Affine.PhysicalCross
end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
end
