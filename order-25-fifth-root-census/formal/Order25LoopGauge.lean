module

public import Order25LoopFlux
import Mathlib.Algebra.BigOperators.Fin

/-! Prove that the possible fluxes of gauge changes form the span of the identity and the
chosen direction. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Loop
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Offsets
open Cycles (v)
open Reversal (plain)
open Walk (translate)

/-- Sum the five values of a field function in the order zero through four. -/
def five (f : F → F) := f 0 + f 1 + f 2 + f 3 + f 4

private theorem five_eq (f : F → F) :
    five f = ∑ k : Fin 5, f k := (Fin.sum_univ_five (show Fin 5 → F from f)).symm

theorem reindex (s : F) (f : F → F) : five (fun k => f (s+k)) = five f := by
  have h : (fun k => f (s+k)) = (fun k => f (move s k)) := by
    funext k
    change f (s+k) = f (k+s)
    rw [add_comm]
  rw [h,five_eq,five_eq]
  exact Equiv.sum_comp (show Equiv.Perm (Fin 5) from move s) (show Fin 5 → F from f)

/-- Indexing the anchored difference at s+k gives the minus sign. -/
theorem affine_flux (f g : W) :
    flux (fun k : F => f + k • g) = (-five g.val) • v plain := by
  apply Subtype.ext
  funext s
  change five (fun k => f.val (s+k)+k*g.val (s+k)-(f.val k+k*g.val k)) = -five g.val*s
  calc
    _ = five (fun k => f.val (s+k)+(s+k-s)*g.val (s+k)) -
        five (fun k => f.val k+k*g.val k) := by unfold five; ring
    _ = five (fun k => f.val k+(k-s)*g.val k) -
        five (fun k => f.val k+k*g.val k) := by
      rw [reindex s (fun y => f.val y+(y-s)*g.val y)]
    _ = _ := by unfold five; ring

theorem ray_flux (l : Line) (h : F → F) :
    flux (fun k => h k • v (path l k)) =
      five (fun k => h k*scale k (path l k)) • v l := by
  rw [form]
  simp only [map_smul,tilted,returning,← mul_smul,five,add_smul]

/-- Form a linear combination of the identity function and the chosen normalized direction. -/
@[expose]
def axes (l : Line) : (F × F) →ₗ[F] W where
  toFun x := x.1 • v plain + x.2 • v l
  map_add' x y := by
    change (x.1+y.1) • v plain + (x.2+y.2) • v l = _
    simp only [add_smul]
    ac_rfl
  map_smul' a x := by
    change (a*x.1) • v plain + (a*x.2) • v l = _
    rw [mul_smul,mul_smul,smul_add,RingHom.id_apply]

/-- The span of the identity and the chosen direction, of dimension one when they coincide. -/
abbrev Plane (l : Line) := LinearMap.range (axes l)

theorem gauge_flux (l : Line) (d : F → W) (hd : d ∈ Gauge (path l)) :
    flux d ∈ Plane l := by
  obtain ⟨f,g,h,hg⟩ := (relation _ _).mp hd
  let t := five (fun k => h k * scale k (path l k))
  have e : d = (fun k => f + k • g) - (fun k => h k • v (path l k)) :=
    funext hg
  refine (LinearMap.mem_range).mpr ⟨(-five g.val,-t),?_⟩
  rw [e,map_sub,affine_flux,ray_flux]
  change (-five g.val) • v plain + (-t) • v l = (-five g.val) • v plain - t • v l
  rw [sub_eq_add_neg]
  exact congrArg _ (neg_smul t (v l))

/-- The anchored function supported at one with value −a there. -/
def impulse (a : F) : W :=
  ⟨fun s => if s=1 then -a else 0,by
    change (if (0:F)=1 then -a else 0) = 0
    exact ite_eq_right zero_ne_one⟩

theorem pulse (l : Line) (a : F) :
    ∃ d : F → W, d ∈ Gauge (path l) ∧ flux d = a • v plain := by
  let d := fun k : F => (0:W) + k • impulse a
  refine ⟨d,(relation _ _).mpr ⟨0,impulse a,fun _ => 0,?_⟩,?_⟩
  · intro k
    rw [zero_smul,sub_zero]
  · have z : ∀ b : F, -five (impulse b).val = b := by decide
    unfold d
    rw [affine_flux,z]

theorem line_dot (l : Line) (b : F) : dot 0 (b • v l) ∈ Gauge (path l) := by
  refine (relation _ _).mpr ⟨0,0,fun k => if k=0 then -b else 0,?_⟩
  intro k
  rw [at_dot,smul_zero,zero_add]
  by_cases h : k=0
  · simp only [ite_eq_left h]
    rw [h,start_at,zero_sub]
    exact (congrArg Neg.neg (neg_smul b (v l))).trans (neg_neg _ ) |>.symm
  · simp only [ite_eq_right h,zero_smul,sub_zero]

theorem realizes (l : Line) (w : W) (hw : w ∈ Plane l) :
    ∃ d, d ∈ Gauge (path l) ∧ flux d = w := by
  obtain ⟨⟨a,b⟩,rfl⟩ := LinearMap.mem_range.mp hw
  obtain ⟨d,hd,e⟩ := pulse l a
  refine ⟨d+dot 0 (b • v l),(Gauge _).add_mem hd (line_dot l b),?_⟩
  rw [map_add,e,at_zero]; rfl

end Order25.RowIncidence.Geometry.Loop
