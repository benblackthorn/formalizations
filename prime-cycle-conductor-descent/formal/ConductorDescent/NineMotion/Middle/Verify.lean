module

public import ConductorDescent.NineMotion.Middle.Advice
public import ConductorDescent.NineMotion.Middle.Account
public import ConductorDescent.NineMotion.Middle.Blocks

/-!
# A report for a block of keys

The Boolean check tests the interval cover, the first tests
on every key and the catalogue addresses of the remaining
points. A separate form handles part of the zero key.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Search Panel Catalogue

/-- Check a whole block of keys and validate the catalogue hints for its exceptions. -/
@[expose] def passes (p : Report) (l u k : ℕ) : Prop :=
  whole (assemble p.1) l u k ∧ assess (rest (assemble p.1)) p.2 = true

/-- Check a segment for the blank key and validate its remaining cases. -/
@[expose] def handles (p : Report) (l u : ℕ) : Prop :=
  segment (assemble p.1) l u ∧ assess (rest (assemble p.1)) p.2 = true

instance (p : Report) (l u k : ℕ) : Decidable (passes p l u k) := by
  unfold passes
  infer_instance

instance (p : Report) (l u : ℕ) : Decidable (handles p l u) := by
  unfold handles
  infer_instance

theorem accepted (l u k : ℕ) (p : Report) (h : passes p l u k) :
    Tally (covered Listed) l u k := whole_tally h.1 (all_answers _ _ h.2)

theorem included (l u : ℕ) (p : Report) (h : handles p l u) :
    interval Listed l u := segment_interval h.1 (all_answers _ _ h.2)

end ConductorDescent.NineMotion.Middle.Certificates
