module

public import BHMainPlantPatch

public section

noncomputable section
namespace BHMain.Plant.Patch

variable {m L : ℕ} {v j : ZMod m}

/-- Each positive center is the triple at path time tag−1. Only the right
    patch exists at tag zero, and it belongs to fibre zero. -/
structure Pin (v j : ZMod m) (L : ℕ) where
  /-- Position along the list starting with the distinguished point. -/
  tag : ℕ
  /-- Select the successor when true and the predecessor otherwise. -/
  east : Bool
  /-- The position lies within the prescribed list. -/
  bound : tag ≤ L
  /-- The initial point has only a forward neighbor. -/
  special : tag=0 → east=true
  /-- The position belongs to the fibre being modified. -/
  slot : fibre v tag = j

private theorem same_pin {x y : Pin v j L} (a : x.tag=y.tag) (b : x.east=y.east) :
    x=y := by
  cases x with
  | mk t r _ _ _ =>
    cases y with
    | mk s w _ _ _ =>
      change t=s at a
      change r=w at b
      cases a
      cases b
      rfl

/-- Index of the neighboring point in the selected direction. -/
def adjacent (x : Pin v j L) : ℕ :=
  if x.east=true then x.tag+1 else x.tag-1

private theorem distance (x : Pin v j L) :
    adjacent x ≤ x.tag+1 ∧ x.tag ≤ adjacent x+1 ∧ adjacent x ≠ x.tag := by
  unfold adjacent
  by_cases r : x.east=true
  · rw [ite_eq_left r]; omega
  · have e : x.tag≠0 := fun a => r (x.special a)
    rw [ite_eq_right r]; omega

private theorem adj_bound (x : Pin v j L) : adjacent x ≤ L+1 := by
  have hx := (distance x).1
  have xb := x.bound
  omega

/-- Point to interchange, with displacement `-v` when the neighbor is the origin. -/
def source (x : Pin v j L) : Vec m (Coord L) :=
  point L (adjacent x) (if adjacent x=0 then -v else 0)

/-- Backward displacement, adjusted at the first auxiliary point. -/
@[expose] def westValue (v : ZMod m) (n : ℕ) : ZMod m := if n=1 then -v else -1
/-- Forward displacement, adjusted at the initial point. -/
@[expose] def eastValue (v : ZMod m) (n : ℕ) : ZMod m := if n=0 then v else 1

/-- Image at the current position with the selected signed displacement. -/
def target (x : Pin v j L) : Vec m (Coord L) :=
  point L x.tag (if x.east=true then eastValue v x.tag else westValue v x.tag)

private theorem different (h : Safe v) (n : ℕ) :
    eastValue v n ≠ westValue v n := by
  unfold eastValue westValue
  by_cases a : n=0
  · rw [a, ite_eq_left (show (0 : ℕ)=0 from rfl), ite_eq_right (by decide : (0 : ℕ)≠1)]
    exact h.neg
  rw [ite_eq_right a]
  by_cases b : n=1
  · rw [ite_eq_left b]
    intro eq
    have e := congrArg (fun x : ZMod m => -x) eq
    apply h.neg
    simpa only [neg_neg] using e.symm
  · rw [ite_eq_right b]
    exact h.signs

private theorem source_inj (h : Safe v) (L : ℕ) (j : ZMod m) :
    Function.Injective (fun x : Pin v j L => source x) := by
  intro x y eq
  change source x = source y at eq
  unfold source at eq
  have t := read_tag h (adj_bound x) (adj_bound y) eq
  have dx := distance x
  have dy := distance y
  have tag := corridor h (x.slot.trans y.slot.symm) (by omega) (by omega)
  apply same_pin tag
  unfold adjacent at t
  cases a : x.east <;> cases b : y.east
  · rfl
  · rw [a,b] at t
    change x.tag-1=y.tag+1 at t
    omega
  · rw [a,b] at t
    change x.tag+1=y.tag-1 at t
    omega
  · rfl

private theorem target_inj (h : Safe v) (L : ℕ) (j : ZMod m) :
    Function.Injective (fun x : Pin v j L => target x) := by
  intro x y eq
  change target x = target y at eq
  unfold target at eq
  have tag := read_tag h
    (Nat.le_trans x.bound (Nat.le_succ L)) (Nat.le_trans y.bound (Nat.le_succ L)) eq
  have c := read_scalar eq
  apply same_pin tag
  rw [tag] at c
  cases a : x.east <;> cases b : y.east
  · rfl
  · rw [a,b] at c
    exact False.elim (different h y.tag c.symm)
  · rw [a,b] at c
    exact False.elim (different h y.tag c)
  · rfl

private theorem apart (h : Safe v) (x y : Pin v j L) : source x ≠ target y := by
  intro eq
  unfold source target at eq
  have t := read_tag h (adj_bound x) (Nat.le_trans y.bound (Nat.le_succ L)) eq
  have dx := distance x
  have k := corridor h (x.slot.trans y.slot.symm) (by omega) (by omega)
  exact dx.2.2 (t.trans k.symm)

/-- Disjoint transpositions implementing the required changes in fibre `j`. -/
def patch (h : Safe v) (L : ℕ) (j : ZMod m) : Equiv.Perm (Vec m (Coord L)) :=
  switches source target (source_inj h L j) (target_inj h L j) (apart h)

private theorem apply_pin (h : Safe v) (x : Pin v j L) :
    patch h L j (source x) = target x :=
  swap_in source target (source_inj h L j) x

private theorem untouched (h : Safe v) (x : Vec m (Coord L))
    (a : ∀ i : Pin v j L, source i ≠ x) (b : ∀ i : Pin v j L, target i ≠ x) :
    patch h L j x=x :=
  swap_off source target x a b

theorem seed_untouched (h : Safe v) (L : ℕ) (j t : ZMod m) (a : t≠v) (b : t≠-v) :
    patch h L j (point L 0 t) = point L 0 t := by
  apply untouched h
  · intro i eq
    unfold source at eq
    have k := read_tag h (adj_bound i) (Nat.zero_le (L+1)) eq
    have e := read_scalar eq
    rw [ite_eq_left k] at e
    exact b e.symm
  · intro i eq
    unfold target at eq
    have k := read_tag h (Nat.le_trans i.bound (Nat.le_succ L)) (Nat.zero_le (L+1)) eq
    have e := read_scalar eq
    rw [ite_eq_left (i.special k), eastValue, ite_eq_left k] at e
    exact a e.symm

theorem center_untouched (h : Safe v) {n : ℕ} (a : 0<n) (b : n≤L) :
    patch h L (fibre v n) (point L n 0) = point L n 0 := by
  apply untouched h
  · intro i eq
    unfold source at eq
    have t := read_tag h (adj_bound i) (Nat.le_trans b (Nat.le_succ L)) eq
    have dx := distance i
    have k := corridor h i.slot (by omega) (by omega)
    exact dx.2.2 (t.trans k.symm)
  · intro i eq
    unfold target at eq
    have t := read_tag h (Nat.le_trans i.bound (Nat.le_succ L)) (Nat.le_trans b (Nat.le_succ L)) eq
    have c := read_scalar eq
    rw [t] at c
    by_cases r : i.east=true
    · rw [ite_eq_left r, eastValue, ite_eq_right (by omega : n≠0)] at c
      exact h.one c
    · rw [ite_eq_right r, westValue] at c
      by_cases s : n=1
      · rw [ite_eq_left s] at c
        apply h.nonzero
        simpa only [neg_neg, neg_zero] using congrArg (fun x : ZMod m => -x) c
      · rw [ite_eq_right s] at c
        apply h.one
        simpa only [neg_neg, neg_zero] using congrArg (fun x : ZMod m => -x) c

theorem east (h : Safe v) {n : ℕ} (b : n≤L) :
    patch h L (fibre v n) (point L (n+1) 0) = point L n (eastValue v n) := by
  let x : Pin v (fibre v n) L := ⟨n,true,b,fun _ => rfl,rfl⟩
  simpa [x, source, adjacent, target] using apply_pin h x

theorem west (h : Safe v) {n : ℕ} (b : n+1≤L) :
    patch h L (fibre v (n+1)) (point L n (if n=0 then -v else 0)) =
      point L (n+1) (westValue v (n+1)) := by
  let x : Pin v (fibre v (n+1)) L := ⟨n+1,false,b,by intro bad; omega,rfl⟩
  simpa [x, source, adjacent, target] using apply_pin h x

end BHMain.Plant.Patch
end
