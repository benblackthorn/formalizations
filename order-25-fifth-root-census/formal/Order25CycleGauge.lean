module

public import Order25CycleKeys
public import Order25CycleSpread
import Mathlib.Algebra.Field.ZMod

/-! Determine when gauge equivalence between invariant pages can be witnessed by invariant
data. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Cycles
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

variable {ι : Type} (T : Chart ι) (c : F) (L : ι → Line)

/-- All changes of the expanded offsets produced by the two row functions and fibre scalars. -/
abbrev fullSpace := LinearMap.range (shear (read (expand T c L)))
/-- A common row function minus one multiple of the chosen direction per cycle. -/
abbrev shortSpace := LinearMap.range (spread L)

/-- Replace the argument of an offset by the next fibre in its cycle. -/
@[expose]
def rekey : (F → W) →ₗ[F] (F → W) where
  toFun d k := d (step T c k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Copy each anchored row function to every fibre in the cycle it labels. -/
@[expose]
def inflate : (ι → W) →ₗ[F] (F → W) where
  toFun d := expand T c d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem full_rel (d : F → W) :
    d ∈ fullSpace T c L ↔ ∃ (f g : W) (h : F → F), ∀ k s,
      (d k).val s = f.val s + k*g.val s - h k * (expand T c L k).val s := by
  rw [fullSpace,LinearMap.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨x.1.1,x.1.2,x.2,?_⟩
    intro k s
    rw [← read_ray (expand T c L) k]; rfl
  · rintro ⟨f,g,h,e⟩
    refine ⟨((f,g),h),?_⟩
    funext k
    apply Subtype.ext
    funext s
    change f.val s + k*g.val s - h k * ray (read (expand T c L)) k s = (d k).val s
    rw [read_ray,e k s]

theorem small_rel (d : ι → W) : d ∈ shortSpace L ↔ ∃ (f : W) (h : ι → F), ∀ j s,
    (d j).val s = f.val s - h j * (L j).val s := by
  rw [shortSpace,LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f,h⟩,rfl⟩
    exact ⟨f,h,fun _ _ => rfl⟩
  · rintro ⟨f,h,e⟩
    refine ⟨(f,h),?_⟩
    funext j
    apply Subtype.ext
    funext s
    exact (e j s).symm

theorem stable {d : F → W} (hd : d ∈ fullSpace T c L) :
    rekey T c d ∈ fullSpace T c L := by
  obtain ⟨f,g,h,e⟩ := (full_rel T c L d).mp hd
  apply (full_rel T c L _).mpr
  refine ⟨f + ((1-T.q)*c) • g, T.q • g, fun k => h (step T c k),?_⟩
  intro k s
  change (d (step T c k)).val s =
    f.val s + (1-T.q)*c*g.val s + k*(T.q*g.val s) - h (step T c k)*(expand T c L k).val s
  rw [e (step T c k) s,expand_step]
  unfold step
  ring

private theorem average_equation (d f g v a b z w u y t r c : F)
    (ha : d = f+a*g-u*v) (hb : d = f+b*g-y*v)
    (hz : d = f+z*g-t*v) (hw : d = f+w*g-r*v)
    (sum : a+b+z+w = 4*c) :
    d = f+c*g - ((4:F)⁻¹ * (u+y+t+r))*v := by
  apply mul_left_cancel₀ (by decide : (4:F) ≠ 0)
  have inv : 4 * ((4:F)⁻¹ * (u+y+t+r)) = u+y+t+r := by
    rw [← mul_assoc,mul_inv_cancel₀ (by decide : (4:F) ≠ 0),one_mul]
  calc
    _ = d+d+d+d := by ring
    _ = (f+a*g-u*v)+(f+b*g-y*v)+(f+z*g-t*v)+(f+w*g-r*v) :=
      congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) ha hb) hz) hw
    _ = 4*f+(a+b+z+w)*g-(u+y+t+r)*v := by ring
    _ = 4*f+(4*c)*g-(4 * ((4:F)⁻¹ * (u+y+t+r)))*v := by rw [sum,inv]
    _ = _ := by ring

/-- Average four successive values of h starting at the representative of cycle j. -/
def meanSlot (h : F → F) (j : ι) : F :=
  let k := atKey T c j
  (4:F)⁻¹ * (h k + h (step T c k) + h (step T c (step T c k)) +
    h (step T c (step T c (step T c k))))

/-- Reflection as well as preservation: the full gauge creates no extra
identifications between lifted invariant offsets. -/
theorem reflected (d : ι → W) :
    inflate T c d ∈ fullSpace T c L ↔ d ∈ shortSpace L := by
  rw [full_rel,small_rel]
  constructor
  · rintro ⟨f,g,h,e⟩
    refine ⟨f + c • g,meanSlot T c h,?_⟩
    intro j s
    let k := atKey T c j
    let u := step T c
    have probe (z : F) (hz : atSlot T c z = j) :
        (d j).val s = f.val s + z*g.val s - h z * (L j).val s := by
      have a := e z s
      change (d (atSlot T c z)).val s =
        f.val s + z*g.val s - h z * (L (atSlot T c z)).val s at a
      rw [hz] at a
      exact a
    have ki : atSlot T c k = j := index_repr T c j
    have i₁ : atSlot T c (u k) = j := (index_step T c k).trans ki
    have i₂ : atSlot T c (u (u k)) = j := (index_step T c (u k)).trans i₁
    have i₃ : atSlot T c (u (u (u k))) = j := (index_step T c (u (u k))).trans i₂
    exact average_equation ((d j).val s) (f.val s) (g.val s) ((L j).val s)
      k (u k) (u (u k)) (u (u (u k))) (h k) (h (u k)) (h (u (u k))) (h (u (u (u k)))) c
      (probe k ki) (probe _ i₁) (probe _ i₂) (probe _ i₃) (key_sum T c k)
  · rintro ⟨f,h,e⟩
    refine ⟨f,0,expand T c h,?_⟩
    intro k s
    change (d (atSlot T c k)).val s =
      f.val s + k*0 - h (atSlot T c k) * (L (atSlot T c k)).val s
    rw [mul_zero,add_zero,e]

end Order25.RowIncidence.Geometry.Cycles
