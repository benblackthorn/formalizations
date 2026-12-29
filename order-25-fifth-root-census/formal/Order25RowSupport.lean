module

public import Order25RowSecant
import Mathlib.Algebra.Field.ZMod

/-! Show that a nonzero shear-kernel coefficient forces a common direction or a single
exceptional fibre. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Representatives of functions modulo constants, anchored at the original s=0. -/
@[expose]
def anchor : Submodule F (F → F) where
  carrier := {f | f 0 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro f g hf hg
    change f 0 = 0 at hf
    change g 0 = 0 at hg
    change f 0 + g 0 = 0
    rw [hf,hg,add_zero]
  smul_mem' := by
    intro c f hf
    change f 0 = 0 at hf
    change c * f 0 = 0
    rw [hf,mul_zero]

/-- Functions vanishing at zero represent field functions modulo constants. -/
abbrev W := ↥anchor
/-- Two anchored row functions and a scalar on each fibre for the shear relation. -/
abbrev Data := (W × W) × (F → F)

/-- Ordered gauge generator: range U + V and kernel presenting U ∩ V. -/
@[expose]
def shear (π : Directions) : Data →ₗ[F] (F → W) where
  toFun x k := ⟨fun s => x.1.1.val s + k*x.1.2.val s - x.2 k * ray π k s, by
    have hf : x.1.1.val 0 = 0 := x.1.1.property
    have hg : x.1.2.val 0 = 0 := x.1.2.property
    change x.1.1.val 0 + k*x.1.2.val 0 - x.2 k * ray π k 0 = 0
    rw [hf,hg,ray_zero]
    ring⟩
  map_add' x y := by
    funext k
    apply Subtype.ext
    funext s
    change (x.1.1.val s+y.1.1.val s) + k*(x.1.2.val s+y.1.2.val s) -
        (x.2 k+y.2 k)*ray π k s =
      (x.1.1.val s + k*x.1.2.val s - x.2 k*ray π k s) +
        (y.1.1.val s + k*y.1.2.val s - y.2 k*ray π k s)
    ring
  map_smul' c x := by
    funext k
    apply Subtype.ext
    funext s
    change c*x.1.1.val s + k*(c*x.1.2.val s) - (c*x.2 k)*ray π k s =
      c*(x.1.1.val s + k*x.1.2.val s - x.2 k*ray π k s)
    ring

theorem range_iff (π : Directions) (d : F → W) :
    d ∈ LinearMap.range (shear π) ↔ ∃ (f g : W) (u : F → F),
      ∀ k s, (d k).val s = f.val s + k*g.val s + u k * dir π k s := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨x.1.1,x.1.2,fun k => -x.2 k * (dir π k 1)⁻¹,?_⟩
    intro k s
    change x.1.1.val s + k*x.1.2.val s - x.2 k * ((dir π k 1)⁻¹ * dir π k s) =
      x.1.1.val s + k*x.1.2.val s + (-x.2 k * (dir π k 1)⁻¹) * dir π k s
    ring
  · rintro ⟨f,g,u,h⟩
    refine ⟨((f,g),fun k => -u k * dir π k 1),?_⟩
    funext k
    apply Subtype.ext
    funext s
    change f.val s + k*g.val s - (-u k * dir π k 1)*ray π k s = (d k).val s
    rw [h k s]
    conv_rhs => rw [dir_ray π k s]
    ring

/-- Gauge data for which f(s) + kg(s) equals the chosen multiple of the direction on every fibre. -/
abbrev E (π : Directions) := LinearMap.ker (shear π)

theorem member (π : Directions) (x : Data) :
    x ∈ E π ↔ ∀ k s, x.1.1.val s + k*x.1.2.val s = x.2 k * ray π k s := by
  rw [E, LinearMap.mem_ker]
  constructor
  · intro h k s
    exact sub_eq_zero.mp (congrArg (fun d : F → W => (d k).val s) h)
  · intro h
    funext k
    apply Subtype.ext
    funext s
    exact sub_eq_zero.mpr (h k s)

/-- The extra line coefficient is unique, not an extra kernel dimension. -/
theorem label {π : Directions} {x : Data} (hx : x ∈ E π) (k : F) :
    x.2 k = x.1.1.val 1 + k*x.1.2.val 1 := by
  have h := (member π x).mp hx k 1
  rw [ray_one,mul_one] at h
  exact h.symm

theorem by_label {π : Directions} {x y : Data} (hx : x ∈ E π) (hy : y ∈ E π)
    (h : ∀ k : F, x.2 k = y.2 k) : x = y := by
  have pair (k s : F) :
      x.1.1.val s + k*x.1.2.val s = y.1.1.val s + k*y.1.2.val s := by
    rw [(member π x).mp hx k s, (member π y).mp hy k s, h k]
  have first (s : F) : x.1.1.val s = y.1.1.val s := by
    simpa only [zero_mul,add_zero] using pair 0 s
  have second (s : F) : x.1.2.val s = y.1.2.val s := by
    have t := pair 1 s
    rw [first s, one_mul, one_mul] at t
    exact add_left_cancel t
  exact Prod.ext (Prod.ext (Subtype.ext (funext first)) (Subtype.ext (funext second))) (funext h)

theorem aligned {π : Directions} {x : Data} (hx : x ∈ E π)
    (a b : F) (ha : x.2 a ≠ 0) (hb : x.2 b ≠ 0) : ray π a = ray π b := by
  apply no_three π a b (2*b-a) (-x.2 a) (2*x.2 b) (x.2 (2*b-a))
    (neg_ne_zero.mpr ha) (mul_ne_zero (by decide : (2:F) ≠ 0) hb)
  intro s
  have h := (member π x).mp hx
  rw [neg_mul, mul_assoc 2, ← h a s, ← h b s, ← h (2*b-a) s]
  ring

/-- Exactly one fibre has a normalized direction different from the other four. -/
@[expose]
def Single (π : Directions) : Prop :=
  ∃ o j : F, ray π o ≠ ray π j ∧ ∀ k : F, k ≠ o → ray π k = ray π j

theorem exception_zero {π : Directions} {x : Data} (hx : x ∈ E π)
    {o j : F} (ne : ray π o ≠ ray π j)
    (rest : ∀ k : F, k ≠ o → ray π k = ray π j) : x.2 o = 0 := by
  by_contra ho
  have out (k : F) (hn : k ≠ o) : x.2 k = 0 := by
    by_contra hk
    exact ne ((aligned hx o k ho hk).trans (rest k hn))
  have move : ∀ i : F, i+1 ≠ i ∧ i+2 ≠ i := by decide
  have h₁ := out (o+1) (move o).1
  have h₂ := out (o+2) (move o).2
  apply ho
  calc
    _ = 2*x.2 (o+1) - x.2 (o+2) := by rw [label hx o, label hx (o+1), label hx (o+2)]; ring
    _ = 0 := by rw [h₁,h₂]; ring

theorem support {π : Directions} {x : Data} (hx : x ∈ E π)
    (j : F) (hj : x.2 j ≠ 0) : Common π ∨ Single π := by
  by_cases h : ∀ k, ray π k = ray π j
  · exact Or.inl ((constant_iff π).mp fun k => (h k).trans (h 0).symm)
  right
  by_contra absent
  apply h
  intro o
  by_contra ne
  have ho : x.2 o = 0 := by
    by_contra no
    exact ne (aligned hx o j no hj)
  apply absent
  refine ⟨o,j,ne,?_⟩
  intro k hk
  refine aligned hx k j ?_ hj
  intro hzero
  have c : (k-o) * x.1.2.val 1 = 0 := by
    calc
      _ = x.2 k - x.2 o := by rw [label hx k, label hx o]; ring
      _ = _ := by rw [hzero,ho,sub_self]
  have slope := (mul_eq_zero.mp c).resolve_left (sub_ne_zero.mpr hk)
  apply hj
  rw [label hx o, slope, mul_zero, add_zero] at ho
  rw [label hx j, slope, mul_zero, add_zero]
  exact ho

end Order25.RowIncidence.Geometry
