/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.EliminationCore

/-!
# Exact fuel use

`Exactly p c v` says that `p` returns `v` and spends exactly `c` units of fuel whenever it
starts with at least `c`. An instruction whose body returns a value does so at its charge
(`Exactly.instr`), and a composition spends the sum of the two amounts (`Exactly.bind`).
-/

public section


namespace HadamardCount.Listing.Bareiss
open Elimination

/-- Predicate that fuel computation `p` returns `v` and spends exactly `c` units of fuel
whenever started with at least `c` units. -/
@[expose] def Exactly {α : Type} (p : FuelM α) (c : ℕ) (v : α) : Prop :=
  ∀ g : ℕ, c≤g → (p.run g).1=some v ∧ (p.run g).2.val=g-c

theorem Exactly.pure {α : Type} (v : α) : Exactly (FuelM.pure v) 0 v := by
  intro g _; simp [FuelM.pure]

theorem Exactly.instr {α : Type} (c : ℕ) (t : Unit → Option α) (v : α) (h : t ()=some v) :
    Exactly (instr c t) c v := by
  intro g hg
  simp [Elimination.instr,hg,h]

theorem Exactly.bind {α β : Type} {p : FuelM α} {f : α → FuelM β} {c d : ℕ} {u : α} {v : β}
    (h : Exactly p c u) (k : Exactly (f u) d v) : Exactly (FuelM.bind p f) (c+d) v := by
  intro g hg
  obtain ⟨h1,h2⟩ := h g (by omega)
  obtain ⟨k1,k2⟩ := k (p.run g).2.val (by omega)
  simp only [FuelM.bind,h1]
  exact ⟨k1,by omega⟩

end HadamardCount.Listing.Bareiss
