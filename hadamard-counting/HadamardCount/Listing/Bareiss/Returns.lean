/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.Fuel
public import HadamardCount.Listing.Program.EliminationFuel
public import HadamardCount.Listing.Program.EliminationPropose

/-!
# Runs that return

`Returns p v` says that `p` returns `v` and spends a fixed amount of fuel whenever it starts
with at least that amount. `loop_preserves`, `fill_preserves` and `grid_preserves` carry an
invariant through loops, filled arrays and grids, and `Represents A r c T` says that the grid
`A` has `r` rows and `c` columns and that reading its entry `(i, j)` returns `T i j`.
-/

public section

namespace HadamardCount.Listing.Bareiss
open Elimination

/-- `p` returns `v` and spends a fixed amount of fuel whenever it starts with at least that
amount. -/
@[expose] def Returns {α : Type} (p : FuelM α) (v : α) : Prop := ∃ c, Exactly p c v

theorem Returns.good {α : Type} {p : FuelM α} {v : α} (h : Returns p v) : GoodRun p v := by
  obtain ⟨c,h⟩ := h; exact ⟨c,fun g hg => (h g hg).1⟩
theorem Returns.pure {α : Type} (v : α) : Returns (pure v : FuelM α) v := ⟨0,Exactly.pure _⟩
theorem Returns.instr {α : Type} (c : ℕ) (f : Unit → Option α) (v : α) (h : f ()=some v) :
    Returns (Elimination.instr c f) v := ⟨c,Exactly.instr c f v h⟩
theorem Returns.bind {α β : Type} {p : FuelM α} {f : α → FuelM β} {u : α} {v : β}
    (h : Returns p u) (k : Returns (f u) v) : Returns (p >>= f) v := by
  obtain ⟨c,h⟩ := h; obtain ⟨d,k⟩ := k
  exact ⟨c+d,h.bind k⟩
theorem Returns.check (P : Prop) [Decidable P] (h : P) : Returns (checkP P) ⟨h⟩ :=
  Returns.instr _ _ _ (by simp [h])

theorem loop_preserves {α : Type} (f : ℕ → α → FuelM α) (P : ℕ → α → Prop) (s : α)
    (k : ℕ) (h0 : P 0 s) (step : ∀ i<k, ∀ x, P i x → ∃ y,
      Returns (f i x) y ∧ P (i+1) y) :
    ∃ y, Returns (loop f k s) y ∧ P k y := by
  induction k with
  | zero => exact ⟨s,Returns.pure _,h0⟩
  | succ k ih =>
    obtain ⟨x,hx,hP⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨y,hy,hQ⟩ := step k (by omega) x hP
    refine ⟨y,?_,hQ⟩
    unfold loop
    apply Returns.bind hx
    apply Returns.bind (Returns.instr 3 (fun _ => some ()) () rfl)
    exact hy

theorem fill_preserves {α : Type} (f : ℕ → FuelM α) (P : ℕ → α → Prop) (k : ℕ)
    (step : ∀ i<k, ∃ v, Returns (f i) v ∧ P i v) :
    ∃ a : Vector α k, Returns (fill f k) a ∧ ∀ (i : ℕ) (hi : i<k), P i a[i] := by
  induction k with
  | zero => exact ⟨#v[],Returns.pure _,by omega⟩
  | succ k ih =>
    obtain ⟨xs,hxs,hs⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨x,hx,hP⟩ := step k (by omega)
    refine ⟨xs.push x,?_,?_⟩
    · unfold fill
      apply Returns.bind hxs
      apply Returns.bind hx
      exact Returns.instr _ _ _ rfl
    · intro i hi
      by_cases hk : i<k
      · rw [Vector.getElem_push_lt hk]; exact hs i hk
      · obtain rfl : i=k := by omega
        rw [Vector.getElem_push_eq]; exact hP

/-- Predicate that grid `A` has dimensions `r × c` and each in-bounds read `(i, j)` returns
a word whose value is `T i j`. -/
@[expose] def Represents {m b : ℕ} (A : Grid m b) (r c : ℕ) (T : ℕ → ℕ → ℤ) : Prop :=
  A.rows=r ∧ A.cols=c ∧ ∀ i<r, ∀ j<c, ∃ x : Word b, Returns (A.read i j) x ∧ x.val=T i j

private theorem offset_lt {i j r c : ℕ} (hi : i<r) (hj : j<c) : i*c+j < r*c := by
  calc i*c+j < i*c+c := Nat.add_lt_add_left hj _
       _ = (i+1)*c := (Nat.succ_mul i c).symm
       _ ≤ r*c := Nat.mul_le_mul_right _ hi

/-- Successful writes of the specified scalars yield a grid whose
in-bounds reads return those scalars. -/
theorem grid_preserves {m b : ℕ} (r c : ℕ) (T : ℕ → ℕ → ℤ)
    (f : ℕ → ℕ → FuelM (Word b)) (hr : r≤m) (hc : c≤2*m)
    (step : ∀ i<r, ∀ j<c, ∃ x, Returns (f i j) x ∧ x.val=T i j) :
    ∃ A : Grid m b, Returns (grid r c f) A ∧ Represents A r c T := by
  let g (off : ℕ) : FuelM (Word b) := do
    let ij ← Elimination.instr 3 (fun _ => some (off/c,off%c))
    f ij.1 ij.2
  have rows (off : ℕ) (hoff : off<r*c) :
      ∃ x, Returns (g off) x ∧ x.val=T (off/c) (off%c) := by
    have hc0 : 0<c := by
      by_cases h0 : c=0
      · simp [h0] at hoff
      · omega
    obtain ⟨x,h,e⟩ := step _ ((Nat.div_lt_iff_lt_mul hc0).mpr hoff) _ (Nat.mod_lt _ hc0)
    exact ⟨x,Returns.bind (f:=fun (ij : ℕ×ℕ) => f ij.1 ij.2) (Returns.instr 3 _ _ rfl) h,e⟩
  obtain ⟨v,hv,he⟩ := fill_preserves g (fun off x => x.val=T (off/c) (off%c)) (r*c) rows
  let A : Grid m b := ⟨r,c,hr,hc,v⟩
  refine ⟨A,?_,rfl,rfl,?_⟩
  · unfold grid
    apply Returns.bind (Returns.instr 3 _ (PLift.up (show r≤m ∧ c≤2*m from ⟨hr,hc⟩))
      (by simp [hr,hc]))
    exact Returns.bind hv (Returns.pure _)
  · intro i hi j hj
    let off := i*c+j
    have ho : off<r*c := offset_lt hi hj
    let x : Word b := v[off]
    refine ⟨x,Returns.instr 5 _ x ?_,?_⟩
    · change (if h : i<r ∧ j<c ∧ i*c+j<r*c then some (v.get ⟨i*c+j,h.2.2⟩) else none) =
        some x
      exact dite_eq_left ⟨hi,hj,ho⟩
    · have hh := he off ho
      have hdiv : off/c=i := by
        dsimp [off]; rw [Nat.mul_comm i c,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,
          Nat.add_zero]
      simpa only [hdiv,show off%c=j from Nat.mul_add_mod_of_lt hj] using hh

end HadamardCount.Listing.Bareiss
