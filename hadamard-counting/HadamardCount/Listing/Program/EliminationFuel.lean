/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.EliminationCore

/-!
# Fuel bounds

`HasCost a c` says that `a` returns a fixed optional value and spends a fixed amount `u ≤ c`
of fuel whenever it starts with at least `c` units. `GoodRun a v` says that `a` returns `v`
whenever it starts with enough fuel. The lemmas give fuel bounds for `pure`, `instr`, `fail`,
binding, loops, filled arrays and grids.
-/

public section


namespace HadamardCount.Listing.Elimination

/-- Predicate that `a` returns a fixed optional value and spends a fixed amount `u ≤ c` of
fuel whenever started with at least `c` units. -/
@[expose] def HasCost {α : Type} (a : FuelM α) (c : ℕ) : Prop :=
  ∃ v : Option α, ∃ u : ℕ, u≤c ∧ ∀ g : ℕ, c≤g →
    (a.run g).1=v ∧ (a.run g).2.val=g-u

theorem HasCost.mono {α : Type} {a : FuelM α} {c d : ℕ} (ha : HasCost a c) (h : c≤d) :
    HasCost a d := by
  obtain ⟨v,u,hu,H⟩ := ha
  exact ⟨v,u,hu.trans h,fun g hg => H g (h.trans hg)⟩

theorem HasCost.stable {α : Type} {a : FuelM α} {c : ℕ} (h : HasCost a c) (g : ℕ) (hg : c≤g) :
    (a.run g).1 = (a.run c).1 ∧ (a.run g).2.val = (a.run c).2.val+(g-c) := by
  obtain ⟨_,_,_,H⟩ := h
  obtain ⟨hc,hu⟩ := H c le_rfl
  obtain ⟨hv,hw⟩ := H g hg
  exact ⟨hv.trans hc.symm,by omega⟩

/-- A fixed value is returned for every sufficiently large fuel allocation. -/
@[expose] def GoodRun {α : Type} (a : FuelM α) (v : α) : Prop :=
  ∃ c : ℕ, ∀ g : ℕ, c≤g → (a.run g).1=some v

theorem GoodRun.at_cost {α : Type} {a : FuelM α} {v : α} {c : ℕ}
    (h : GoodRun a v) (hc : HasCost a c) : (a.run c).1 = some v := by
  obtain ⟨k,H⟩ := h
  exact (hc.stable (max k c) (le_max_right ..)).1.symm.trans (H _ (le_max_left ..))

theorem pure_cost {α : Type} (x : α) : HasCost (pure x : FuelM α) 0 :=
  ⟨some x,0,le_rfl,fun _ _ => ⟨rfl,rfl⟩⟩

theorem instr_cost {α : Type} (f : Unit → Option α) (c : ℕ) : HasCost (instr c f) c := by
  refine ⟨f (),c,le_rfl,?_⟩
  intro g hg
  simp [instr,hg]

theorem fail_cost {α : Type} : HasCost (fail : FuelM α) 1 := instr_cost _ _

theorem bind_cost {α β : Type} {p : FuelM α} {f : α → FuelM β} {c d : ℕ}
    (hp : HasCost p c) (hf : ∀ a, HasCost (f a) d) :
    HasCost (p >>= f) (c+d) := by
  obtain ⟨v,u,hu,hp'⟩ := hp
  cases v with
  | none =>
    refine ⟨none,u,by omega,?_⟩
    intro g hg
    obtain ⟨hv,hw⟩ := hp' g (by omega)
    change ((FuelM.bind p f).run g).1=_ ∧ ((FuelM.bind p f).run g).2.val=_
    simp only [FuelM.bind,hv,hw,and_self]
  | some a =>
    obtain ⟨y,t,ht,hf'⟩ := hf a
    refine ⟨y,u+t,by omega,?_⟩
    intro g hg
    obtain ⟨hv,hw⟩ := hp' g (by omega)
    obtain ⟨hv',hw'⟩ := hf' (p.run g).2.val (by omega)
    change ((FuelM.bind p f).run g).1=_ ∧ ((FuelM.bind p f).run g).2.val=_
    simp only [FuelM.bind,hv]
    exact ⟨hv',hw'.trans (by rw [hw,Nat.sub_sub])⟩

theorem GoodRun.pure {α : Type} (x : α) : GoodRun (pure x : FuelM α) x :=
  ⟨0,fun _ _ => rfl⟩

/-- If `p` has a fuel bound and returns `v` with enough fuel, and `f v` returns `w` with enough
fuel, then `p >>= f` returns `w` with enough fuel. -/
theorem GoodRun.bind {α β : Type} {p : FuelM α} {f : α → FuelM β} {v : α} {w : β} {c : ℕ}
    (h : GoodRun p v) (hc : HasCost p c) (hf : GoodRun (f v) w) : GoodRun (p >>= f) w := by
  obtain ⟨k,H⟩ := hf
  have h0 := h.at_cost hc
  obtain ⟨v',u,hu,Hu⟩ := hc
  refine ⟨c+k,?_⟩
  intro g hg
  have hcg : c≤g := by omega
  have hv := (Hu g hcg).1.trans ((Hu c le_rfl).1.symm.trans h0)
  have hleft := (Hu g hcg).2
  change ((FuelM.bind p f).run g).1=_
  simp only [FuelM.bind,hv]
  exact H _ (by omega)

theorem loop_cost {α : Type} (f : ℕ → α → FuelM α) (t : ℕ) (hf : ∀ i a, HasCost (f i a) t)
    (k : ℕ) (a : α) : HasCost (loop f k a) (k*(3+t)) := by
  induction k generalizing a with
  | zero => simpa [loop] using pure_cost a
  | succ k ih =>
    have h := bind_cost (ih a) (fun v => bind_cost (instr_cost (fun _ => some ()) 3)
      (fun _ => hf k v))
    simpa only [loop,Nat.succ_mul] using h

theorem fill_cost {α : Type} (f : ℕ → FuelM α) (t : ℕ) (hf : ∀ i, HasCost (f i) t)
    (k : ℕ) : HasCost (fill f k) (k*(t+k+4)) := by
  induction k with
  | zero => simpa [fill] using pure_cost (#v[] : Vector α 0)
  | succ k ih =>
    have h := bind_cost ih (fun v => bind_cost (hf k)
      (fun a => instr_cost (fun _ => some (v.push a)) (k+4)))
    apply h.mono
    simp only [Nat.succ_mul,Nat.mul_add,Nat.mul_succ]
    omega

theorem grid_cost {m b : ℕ} (r c t : ℕ) (f : ℕ → ℕ → FuelM (Word b))
    (hf : ∀ i j, HasCost (f i j) t) :
    HasCost (grid (m:=m) r c f) (3+r*c*(3+t+r*c+4)) := by
  unfold grid
  apply bind_cost (instr_cost _ _)
  intro h
  apply bind_cost (c:=r*c*(3+t+r*c+4)) (d:=0)
  · apply fill_cost
    intro off
    apply bind_cost (instr_cost _ 3)
    intro ij; exact hf ij.1 ij.2
  · intro a; exact pure_cost _

end HadamardCount.Listing.Elimination
