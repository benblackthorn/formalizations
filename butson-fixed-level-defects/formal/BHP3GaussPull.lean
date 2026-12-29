module

public import BHP3GaussDual
public import BHP3GaussFiber

public section

/- For an active basis permutation P_T, pull T is P_T⁻¹.
The changed character is the row label on the right, not its inverse. -/
namespace BHP3Rect.Transport
open BHP3Rect.Gauss

variable {K : Type*} [CommRing K]

/-- Pull an array back along a permutation of the entries. -/
@[expose] def pull (T : Site ≃ Site) (f : Tape K) (a : Site) : K := f (T a)

omit [CommRing K] in
theorem undo (T : Site ≃ Site) (f : Tape K) : pull T.symm (pull T f) = f := by
  funext a
  change f (T (T.symm a)) = f a
  rw [T.apply_symm_apply]

omit [CommRing K] in
theorem redo (T : Site ≃ Site) (f : Tape K) : pull T (pull T.symm f) = f := by
  funext a
  change f (T.symm (T a)) = f a
  rw [T.symm_apply_apply]

/-- The permutation preserves the zero-margin condition in both directions. -/
def Keeps (K : Type*) [CommRing K] (T : Site ≃ Site) : Prop :=
  ∀ f : Tape K, W (pull T f) ↔ W f

private theorem sum_axis (A : Axis ≃ Axis) (g : Axis → K) :
    (∀ i, g (A i) = 0) ↔ ∀ i, g i = 0 := by
  constructor
  · intro h j
    have hj := h (A.symm j)
    rw [A.apply_symm_apply] at hj
    exact hj
  · intro h i
    exact h (A i)

theorem same_W (A : Axis ≃ Axis) : Keeps K (same A) := by
  intro f
  have hr (i : Axis) : (∑ j : Axis, pull (same A) f (i,j)) = ∑ j : Axis, f (A i,j) :=
    Equiv.sum_comp A (fun j => f (A i,j))
  have hc (j : Axis) : (∑ i : Axis, pull (same A) f (i,j)) = ∑ i : Axis, f (i,A j) :=
    Equiv.sum_comp A (fun i => f (i,A j))
  simp only [W,hr,hc]
  exact and_congr (sum_axis A (fun i => ∑ j : Axis, f (i,j)))
    (sum_axis A (fun j => ∑ i : Axis, f (i,j)))

theorem y_W : Keeps K y := by
  intro f
  have hr (i : Axis) : (∑ j : Axis, pull y f (i,j)) = ∑ j : Axis, f (j,fromRow i) :=
    Equiv.sum_comp fromCol (fun j => f (j,fromRow i))
  have hc (j : Axis) : (∑ i : Axis, pull y f (i,j)) = ∑ i : Axis, f (fromCol j,i) :=
    Equiv.sum_comp fromRow (fun i => f (fromCol j,i))
  simp only [W,hr,hc]
  exact (and_congr (sum_axis fromRow (fun j => ∑ i : Axis, f (i,j)))
    (sum_axis fromCol (fun i => ∑ j : Axis, f (i,j)))).trans and_comm

variable {T : Site ≃ Site} {L : Plane ≃ Plane} {dual : Plane → Plane}

theorem Routes.active (g : Routes T L dual) (χ : Phase K) (ν : Plane) (f : Tape K) :
    Active χ (dual ν) (pull T f) ↔ Active χ ν f := by
  constructor
  · intro h a v
    obtain ⟨b,rfl⟩ := T.surjective a
    obtain ⟨w,rfl⟩ := L.surjective v
    have hb := h b w
    unfold pull at hb
    rw [g.moved, g.paired] at hb
    exact hb
  · intro h a v
    unfold pull
    rw [g.moved, g.paired]
    exact h (T a) (L v)

theorem Routes.fiber (g : Routes T L dual) (k : Keeps K T)
    (χ : Phase K) (ν : Plane) (f : Tape K) :
    Fiber χ (dual ν) (pull T f) ↔ Fiber χ ν f :=
  and_congr (g.active χ ν f) (k f)

-- Return to α,β in the projector itself, not just the two addresses.

end BHP3Rect.Transport
