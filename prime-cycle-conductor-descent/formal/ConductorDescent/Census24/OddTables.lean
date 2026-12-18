module

public import ConductorDescent.Census24.OddCoded
public import ConductorDescent.Census24.OddTableThree
public import ConductorDescent.Census24.OddTableFour

/-!
# Reusing the tables for three and four magnitudes
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template

/-- The two larger tables are shared by many different primes. -/
@[expose]
noncomputable def table (b : ℕ) : List Template :=
  if b = 3 then table3 else if b = 4 then table4 else templates b

theorem table_eq (b : ℕ) : templates b = table b := by
  unfold table
  split
  · subst b
    exact table3_eq
  split
  · subst b
    exact table4_eq
  rfl

theorem no_palette {q : ℕ} [Fact q.Prime] (hq : q.Coprime 5) (hn : 2 < q)
    {p : List ℕ} (hd : p.Nodup) (ht : ∀ t ∈ table p.length, ¬Printed q (readRows q p t)) :
    ¬Uses q p := by
  intro hu
  obtain ⟨t,hm,he⟩ := template_of_uses hq hn hd hu
  rw [table_eq] at hm
  exact ht t hm he

end ConductorDescent.Census24.OddLabels
