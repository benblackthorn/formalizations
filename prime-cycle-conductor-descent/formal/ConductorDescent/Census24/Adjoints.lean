module

public import ConductorDescent.Census24.Reflection
public import ConductorDescent.Census24.Nodes

/-!
# The two independent adjoints

After the common changes of time and alphabet we may take the
adjoint of either row. This reverses both signs on that row.
The resulting action injects the original fibre into its image.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- Take the adjoint when the flag is set. -/
def maybeAdjoint (e : Bool) (w : Word) : Word := if e then adjoint w else w

/-- Combine a common scale with one choice of adjoint. -/
@[expose]
def signedScale (e : Bool) (c : ZMod 5) : ZMod 5 := if e then -c else c

/-- The row action with its individual shift and adjoint. -/
def action (m : Bool) (c : ZMod 5) (e : Bool) (u : ℕ) : Word → Word :=
  changeRow (m ^^ e) (signedScale e c) u

/-- The action on a stored frame. -/
@[expose]
def move (m : Bool) (c : ZMod 5) (e : Bool) (u a : ℕ) : ℕ :=
  store 3 (moved (m ^^ e) (signedScale e c) u (columns a))

variable {c : ZMod 5} {P : Words}

theorem signed_ne (hc : c ≠ 0) (e : Bool) : signedScale e c ≠ 0 := by
  cases e <;> simp [signedScale, hc]

theorem action_eq (m : Bool) (c : ZMod 5) (e : Bool) (u : ℕ) (w : Word) :
    action m c e u w = maybeAdjoint e (fun x => c^3 * shift u w (direction m * x)) := by
  funext x
  cases m <;> cases e <;>
    simp [action, signedScale, changeRow, direction, maybeAdjoint, adjoint, pow_succ]

private theorem optional (h : Valid P) (e f : Bool) :
    Valid (maybeAdjoint e P.1,maybeAdjoint f P.2) := by
  cases e <;> cases f
  · exact h
  · exact h.second_adjoint
  · exact h.first_adjoint
  exact h.first_adjoint.second_adjoint

theorem action_valid (m : Bool) (hc : c ≠ 0) (e f : Bool) (u v : ℕ) (h : Valid P) :
    Valid (action m c e u P.1,action m c f v P.2) := by
  have nz : ∀ a : ZMod 5, a ≠ 0 → a^3 ≠ 0 := by decide
  rw [action_eq, action_eq]
  exact optional (((h.translate u v).dilate (direction_sq m)).scale (nz c hc)) e f

private theorem action_reads {w : Word} {a : ℕ} (m : Bool) (hc : c ≠ 0) (e : Bool)
    (u : ℕ) (hw : Balanced w) (ha : Reads 3 w (columns a)) (hv : Balanced (action m c e u w)) :
    Reads 3 (action m c e u w) (columns (move m c e u a)) := by
  unfold action move
  exact (ha.moved hw (m ^^ e) (signed_ne hc e) u).stored hv

private theorem pair_bound (p : Node) (x y : ℕ) (f g : Word → Word)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hv : ∀ Q : Words, Valid Q → Valid (f Q.1,g Q.2))
    (left : ∀ w, Balanced w → Reads 3 w (columns p.1) → Balanced (f w) →
      Reads 3 (f w) (columns x))
    (right : ∀ w, Balanced w → Reads 3 w (columns p.2) → Balanced (g w) →
      Reads 3 (g w) (columns y)) : (atNode 3 p).card ≤ (atNode 3 (x,y)).card := by
  apply card_le_card_of_injOn (fun Q => (f Q.1,g Q.2))
  · intro Q hQ
    obtain ⟨h,ha,hb⟩ := mem_fibre.mp hQ
    have h' := hv Q h
    exact mem_fibre.mpr ⟨h',left _ h.1 ha h'.1,right _ h.2.1 hb h'.2.1⟩
  intro Q _ R _ eq
  exact Prod.ext (hf (congrArg Prod.fst eq)) (hg (congrArg Prod.snd eq))

theorem moved_bound (p : Node) (m : Bool) (hc : c ≠ 0) (e f : Bool) (u v : ℕ) :
    (atNode 3 p).card ≤ (atNode 3 (move m c e u p.1,move m c f v p.2)).card := by
  exact pair_bound p _ _ (action m c e u) (action m c f v)
    (change_inj (m ^^ e) (signed_ne hc e) u) (change_inj (m ^^ f) (signed_ne hc f) v)
    (fun _ h => action_valid m hc e f u v h)
    (fun _ => action_reads m hc e u) (fun _ => action_reads m hc f v)

end ConductorDescent.Census24
