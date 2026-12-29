module

public import Order25LinesCyclicCore

/-! Describe the induced action on both row functions and the fibre data. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (Labels W Data)

/-- A row map fixing zero and moving one, of order dividing four, with a nonzero fibre scale. -/
structure Spin where
  /-- The row permutation fixes zero, moves one and has fourth power the identity. -/
  r : Perm5
  /-- The common nonzero multiplier of the fibre labels. -/
  q : Nonzero5
  zero : r 0 = 0
  moved : r 1 ≠ 1
  cycle : ∀ s, r (r (r (r s))) = s

namespace Spin

/-- The combined substitution acts by r on the rows and by multiplication by q on fibres. -/
@[expose]
def actor (c : Spin) : Gamma := (c.r,c.q,0)

/-- The image of fibre k under the scale q. -/
@[expose]
def key (c : Spin) (k : F) := c.q.val*k

theorem clock_key (c : Spin) (k : F) : clock c.actor k = c.key k :=
  add_zero _

theorem fourth (c : Spin) (k : F) : c.key (c.key (c.key (c.key k))) = k :=
  (by decide : ∀ x y : F, x ≠ 0 → x*(x*(x*(x*y))) = y) _ k c.q.property

/-- The slope read from the transformed normalized direction at row one. -/
@[expose]
def gain (c : Spin) (L : Labels) (k : F) : F :=
  (L (c.key k)).val (c.r 1)

theorem edge (c : Spin) (L : Labels) (hs : Stable c.actor L) (k s : F) :
    (L (c.key k)).val (c.r s) = c.gain L k * (L k).val s := by
  have h := stable_step c.actor L hs k
  rw [clock_key] at h
  obtain ⟨a,b,_,h⟩ := h
  change ∀ x, (L (c.key k)).val (c.r x) = a * (L k).val x + b at h
  have h0 := h 0
  rw [c.zero,(L _).property.1,(L _).property.1,mul_zero,zero_add] at h0
  subst b
  have h1 := h 1
  rw [(L _).property.2,mul_one,add_zero] at h1
  unfold gain
  rw [h1,h,add_zero]

theorem gain_lap (c : Spin) (L : Labels) (hs : Stable c.actor L) (k : F) :
    c.gain L k * (c.gain L (c.key k) * (c.gain L (c.key (c.key k)) *
      (c.gain L (c.key (c.key (c.key k)))))) = 1 := by
  have h := c.edge L hs (c.key (c.key (c.key k))) (c.r (c.r (c.r 1)))
  rw [c.edge L hs (c.key (c.key k)),c.edge L hs (c.key k),c.edge L hs k,
      c.fourth,c.cycle,(L k).property.2] at h
  calc
    _ = c.gain L (c.key (c.key (c.key k))) *
      (c.gain L (c.key (c.key k)) * (c.gain L (c.key k) * (c.gain L k * 1))) := by ring
    _ = 1 := h.symm

/-- Pull a function vanishing at zero back along the row permutation. -/
@[expose]
def drag (c : Spin) (w : W) : W :=
  ⟨fun s => w.val (c.r s),by
    change w.val (c.r 0) = 0
    rw [c.zero]
    exact w.property⟩

/-- Substitute the scaled fibre and pull back each of its row functions by r. -/
@[expose]
def move (c : Spin) : (F → W) →ₗ[F] (F → W) where
  toFun x k := c.drag (x (c.key k))
  map_add' := by intro x y; funext k; apply Subtype.ext; funext s; rfl
  map_smul' := by intro a x; funext k; apply Subtype.ext; funext s; rfl

/-- Transform the two row functions and rescale the shifted fibre coefficients by their gains. -/
@[expose]
def gears (c : Spin) (L : Labels) : Data →ₗ[F] Data where
  toFun a := ((c.drag a.1.1,c.q.val • c.drag a.1.2),
    fun k => c.gain L k * a.2 (c.key k))
  map_add' := by
    intro a b
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · apply Subtype.ext; funext s; rfl
    · apply Subtype.ext
      funext s
      exact mul_add c.q.val (a.1.2.val (c.r s)) (b.1.2.val (c.r s))
    · funext k
      exact mul_add _ _ _
  map_smul' := by
    intro b a
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · apply Subtype.ext; funext s; rfl
    · apply Subtype.ext
      funext s
      exact mul_left_comm c.q.val b (a.1.2.val (c.r s))
    · funext k
      exact mul_left_comm (c.gain L k) b (a.2 (c.key k))

end Spin

end LegendrePairs.Order25.Lines.Orbit.Tame
