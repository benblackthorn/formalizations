module

public import BHMainPlantPath

import Mathlib.Tactic.Ring

public section

noncomputable section
namespace BHMain.Plant.Patch

section Exchange

variable {I X : Type} (f g : I → X)

/-- Swap the two lists of endpoints, fixing everything else. -/
def exchange (x : X) : X := by
  classical
  exact if a : ∃ i, f i = x then g (Classical.choose a)
    else if b : ∃ i, g i = x then f (Classical.choose b) else x

theorem swap_in (hf : Function.Injective f) (i : I) :
    exchange f g (f i) = g i := by
  have p : ∃ t, f t = f i := ⟨i,rfl⟩
  rw [exchange, dite_eq_left p, hf (Classical.choose_spec p)]

theorem swap_out (hg : Function.Injective g) (cross : ∀ i j, f i ≠ g j) (i : I) :
    exchange f g (g i) = f i := by
  have n : ¬ ∃ t, f t = g i := by
    rintro ⟨t,h⟩
    exact cross t i h
  have p : ∃ t, g t = g i := ⟨i,rfl⟩
  rw [exchange, dite_eq_right n, dite_eq_left p, hg (Classical.choose_spec p)]

theorem swap_off (x : X) (nf : ∀ i, f i ≠ x) (ng : ∀ i, g i ≠ x) :
    exchange f g x = x := by
  have a : ¬ ∃ i, f i = x := fun ⟨i,h⟩ => nf i h
  have b : ¬ ∃ i, g i = x := fun ⟨i,h⟩ => ng i h
  rw [exchange, dite_eq_right a, dite_eq_right b]

theorem twice (hf : Function.Injective f) (hg : Function.Injective g)
    (cross : ∀ i j, f i ≠ g j) (x : X) : exchange f g (exchange f g x) = x := by
  by_cases a : ∃ i, f i = x
  · obtain ⟨i,rfl⟩ := a
    rw [swap_in f g hf, swap_out f g hg cross]
  by_cases b : ∃ i, g i = x
  · obtain ⟨i,rfl⟩ := b
    rw [swap_out f g hg cross, swap_in f g hf]
  have fx := swap_off f g x (fun i e => a ⟨i,e⟩) (fun i e => b ⟨i,e⟩)
  rw [fx, fx]

/-- Involution interchanging matching points of two disjoint injective lists. -/
@[expose] def switches (hf : Function.Injective f) (hg : Function.Injective g)
    (cross : ∀ i j, f i ≠ g j) : Equiv.Perm X where
  toFun := exchange f g
  invFun := exchange f g
  left_inv := twice f g hf hg cross
  right_inv := twice f g hf hg cross

end Exchange

variable {m L : ℕ} {u v : ZMod m}

/-- Separation conditions on the residues used for the interchanges. -/
structure Safe (v : ZMod m) : Prop where
  /-- The residue ring is nontrivial. -/
  one : (1 : ZMod m) ≠ 0
  /-- Positive and negative unit steps are distinct. -/
  signs : (1 : ZMod m) ≠ -1
  /-- The initial displacement avoids the origin. -/
  nonzero : v ≠ 0
  /-- The displacement differs from the forward unit step. -/
  pos : v ≠ 1
  /-- The displacement differs from the backward unit step. -/
  neg : v ≠ -1

/-- No lower bound on m is needed besides a unit other than the two signs. -/
theorem safety [NeZero m] (uv : u*v=1) (hu : u ≠ 1) (hn : u ≠ -1) : Safe v := by
  have pos : v ≠ 1 := by
    intro eq
    apply hu
    simpa only [eq, mul_one] using uv
  have neg : v ≠ -1 := by
    intro eq
    have hn' : -u=1 := by simpa only [eq, mul_neg, mul_one] using uv
    apply hn
    simpa only [neg_neg] using congrArg (fun z : ZMod m => -z) hn'
  have nz : v ≠ 0 := by
    intro eq
    apply pos
    have bad : (0 : ZMod m)=1 := by simpa only [eq, mul_zero] using uv
    exact eq.trans bad
  have one : (1 : ZMod m) ≠ 0 := by
    intro e
    apply nz
    calc
      v = v * 1 := (mul_one _).symm
      _ = 0 := by rw [e, mul_zero]
  have signs : (1 : ZMod m) ≠ -1 := by
    intro eq
    have two : (1 : ZMod m)+1=0 := by
      calc
        _ = (-1 : ZMod m)+1 := by rw [← eq]
        _ = 0 := neg_add_cancel _
    have span : ∀ n : ℕ, (n : ZMod m)=0 ∨ (n : ZMod m)=1 := by
      intro n
      induction n with
      | zero => left; rw [Nat.cast_zero]
      | succ n ih =>
        rw [Nat.cast_succ]
        rcases ih with e|e
        · right; rw [e, zero_add]
        · left; rw [e, two]
    have cap := span v.val
    rw [ZMod.natCast_zmod_val] at cap
    exact cap.elim nz pos
  exact ⟨one,signs,nz,pos,neg⟩

/-- One distinguished coordinate and `L+1` auxiliary coordinates. -/
abbrev Coord (L : ℕ) := Option (Fin (L+1))

/-- Tag zero is the seed line. Tag n+1 is the line through t_n. -/
@[expose] def point (L n : ℕ) (a : ZMod m) : Vec m (Coord L)
  | none => a
  | some i => if i.val+1=n then 1 else 0

theorem read_scalar {n k : ℕ} {a b : ZMod m}
    (eq : point L n a = point L k b) : a=b :=
  congrFun eq none

private theorem read_positive (h : Safe v) {n k : ℕ} {a b : ZMod m}
    (lo : 0<n) (hi : n≤L+1) (eq : point L n a = point L k b) : n=k := by
  let i : Fin (L+1) := ⟨n-1,by omega⟩
  have ti : i.val+1=n := by dsimp [i]; omega
  have e := congrFun eq (some i)
  change (if i.val+1=n then (1 : ZMod m) else 0) =
    (if i.val+1=k then 1 else 0) at e
  by_contra bad
  rw [ti, ite_eq_left (show n=n from rfl), ite_eq_right bad] at e
  exact h.one e

theorem read_tag (h : Safe v) {n k : ℕ} {a b : ZMod m}
    (hn : n≤L+1) (hk : k≤L+1) (eq : point L n a = point L k b) : n=k := by
  by_cases l : 0<n
  · exact read_positive h l hn eq
  by_cases r : 0<k
  · exact (read_positive h r hk eq.symm).symm
  omega

/-- The initial fibre is zero and subsequent fibres start at `v` and advance by one. -/
@[expose] def fibre (v : ZMod m) : ℕ → ZMod m
  | 0 => 0
  | n+1 => v+(n : ZMod m)

private theorem near (h : Safe v) (n : ℕ) :
    fibre v n ≠ fibre v (n+1) ∧ fibre v n ≠ fibre v (n+2) := by
  cases n with
  | zero =>
    change (0 : ZMod m) ≠ v + ((0 : ℕ) : ZMod m) ∧ (0 : ZMod m) ≠ v + ((1 : ℕ) : ZMod m)
    rw [Nat.cast_zero, add_zero, Nat.cast_one]
    refine ⟨Ne.symm h.nonzero, ?_⟩
    intro e
    apply h.neg
    calc
      v = (v+1)-1 := by ring
      _ = -1 := by rw [← e, zero_sub]
  | succ n =>
    change v+(n : ZMod m) ≠ v+((n.succ : ℕ) : ZMod m) ∧
      v+(n : ZMod m) ≠ v+((n.succ.succ : ℕ) : ZMod m)
    simp only [Nat.cast_succ]
    constructor
    · intro e
      have eq : (n : ZMod m) = (n : ZMod m)+1 := add_left_cancel e
      apply h.one
      calc
        _ = ((n : ZMod m)+1) - (n : ZMod m) := by ring
        _ = 0 := by rw [← eq, sub_self]
    · intro e
      have eq : (n : ZMod m) = (n : ZMod m)+1+1 := add_left_cancel e
      apply h.signs
      calc
        _ = ((n : ZMod m)+1+1) - (n : ZMod m) - 1 := by ring
        _ = -1 := by rw [← eq, sub_self, zero_sub]

theorem corridor (h : Safe v) {n k : ℕ} (same : fibre v n = fibre v k)
    (a : n≤k+2) (b : k≤n+2) : n=k := by
  have dis : n=k ∨ k=n+1 ∨ k=n+2 ∨ n=k+1 ∨ n=k+2 := by omega
  rcases dis with h0|h1|h2|h3|h4
  · exact h0
  · rw [h1] at same; exact False.elim ((near h n).1 same)
  · rw [h2] at same; exact False.elim ((near h n).2 same)
  · rw [h3] at same; exact False.elim ((near h k).1 same.symm)
  · rw [h4] at same; exact False.elim ((near h k).2 same.symm)

end BHMain.Plant.Patch
end
