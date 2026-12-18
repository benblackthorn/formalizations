module

public import ConductorDescent.Census24.OddInverse

/-!
# The seven first-moment certificates

Each computation proposes a left inverse after omitting the
column for site one of the second row. The relations hold over the
same modulus, independent of the representative.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Linear

private noncomputable def witness0 : List ℕ :=
  eval% (let e := (delta% Census.entry) 0
    (delta% proposal) ((delta% sample) e.1 e.2.1))

private theorem verified0 : check (Census.seed 0) witness0 := by decide +kernel

theorem exact0 {q : ℕ} [Fact q.Prime] (hq : q ∣ base) :
    Exact q (Census.seed 0) :=
  exact_of_check hq verified0

private noncomputable def witness1 : List ℕ :=
  eval% (let e := (delta% Census.entry) 1
    (delta% proposal) ((delta% sample) e.1 e.2.1))

private theorem verified1 : check (Census.seed 1) witness1 := by decide +kernel

theorem exact1 {q : ℕ} [Fact q.Prime] (hq : q ∣ base) :
    Exact q (Census.seed 1) :=
  exact_of_check hq verified1

private noncomputable def witness2 : List ℕ :=
  eval% (let e := (delta% Census.entry) 2
    (delta% proposal) ((delta% sample) e.1 e.2.1))

private theorem verified2 : check (Census.seed 2) witness2 := by decide +kernel

theorem exact2 {q : ℕ} [Fact q.Prime] (hq : q ∣ base) :
    Exact q (Census.seed 2) :=
  exact_of_check hq verified2

private noncomputable def witness3 : List ℕ :=
  eval% (let e := (delta% Census.entry) 3
    (delta% proposal) ((delta% sample) e.1 e.2.1))

private theorem verified3 : check (Census.seed 3) witness3 := by decide +kernel

theorem exact3 {q : ℕ} [Fact q.Prime] (hq : q ∣ base) :
    Exact q (Census.seed 3) :=
  exact_of_check hq verified3

private noncomputable def witness4 : List ℕ :=
  eval% (let e := (delta% Census.entry) 4
    (delta% proposal) ((delta% sample) e.1 e.2.1))

private theorem verified4 : check (Census.seed 4) witness4 := by decide +kernel

theorem exact4 {q : ℕ} [Fact q.Prime] (hq : q ∣ base) :
    Exact q (Census.seed 4) :=
  exact_of_check hq verified4

private noncomputable def witness5 : List ℕ :=
  eval% (let e := (delta% Census.entry) 5
    (delta% proposal) ((delta% sample) e.1 e.2.1))

private theorem verified5 : check (Census.seed 5) witness5 := by decide +kernel

theorem exact5 {q : ℕ} [Fact q.Prime] (hq : q ∣ base) :
    Exact q (Census.seed 5) :=
  exact_of_check hq verified5

private noncomputable def witness24 : List ℕ :=
  eval% (let e := (delta% Census.entry) 24
    (delta% proposal) ((delta% sample) e.1 e.2.1))

private theorem verified24 : check (Census.seed 24) witness24 := by decide +kernel

theorem exact24 {q : ℕ} [Fact q.Prime] (hq : q ∣ base) :
    Exact q (Census.seed 24) :=
  exact_of_check hq verified24

end Linear

end ConductorDescent.Census24.OddLabels
