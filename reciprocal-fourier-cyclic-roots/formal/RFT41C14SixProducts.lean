module

public import RFT41C14SixProfiles

public section

/- Tensor contraction over *actual* masks. A caller must supply an equality on every indicated
pair, not a numerical total or evidence only on the masks it elects to count. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

variable {i j m n : ℕ}

/-- List of pairs of integer contributions from row and column layers. -/
abbrev Tariff := List (Fee × Fee)

/-- Sum of products of row and column contributions over the list. -/
@[expose] def value (a b : Fee → ℤ) : Tariff → ℤ
  | [] => 0
  | (f,g)::t => a f * b g + value a b t

/-- Integer rank defect of a mask pair. -/
@[expose] def loss (q : ℂ) (U V : Side) := (defect (actual q) (U,V):ℤ)
/-- Rank defect restricted to the prescribed pair of layer sizes. -/
@[expose] def fixed (q : ℂ) (i j m n : ℕ) (U V : Side) :=
  if shape i j U ∧ shape m n V then loss q U V else 0
/-- Total rank defect at the prescribed four layer sizes. -/
@[expose] def block (q : ℂ) (i j m n : ℕ) :=
  ∑ p : Masks, fixed q i j m n p.1 p.2

/-- The stated product sum equals the defect throughout the indicated block. -/
@[expose] def priced (q : ℂ) (i j m n : ℕ) (t : Tariff) : Prop :=
  ∀ U V, shape i j U → shape m n V →
    loss q U V=value (atKeys U) (atKeys V) t

theorem loss_reverse (q : ℂ) (U V : Side) : loss q V U=loss q U V := by
  change ((min V.card U.card-actual q (V,U):ℕ):ℤ) =
    ((min U.card V.card-actual q (U,V):ℕ):ℤ)
  rw [actual_swap,min_comm]

theorem block_reverse (q : ℂ) (i j m n : ℕ) : block q m n i j=block q i j m n := by
  unfold block
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
  change fixed q m n i j V U=fixed q i j m n U V
  unfold fixed
  simp only [loss_reverse q U V, and_comm]

private theorem eval_sum (a : j ≤ i) (b : n ≤ m) (t : Tariff) :
    (∑ p : Masks, value (fun f => charge i j f p.1) (fun g => charge m n g p.2) t) =
      value (bill i j) (bill m n) t := by
  induction t with
  | nil => simp [value]
  | cons fg t ih =>
    obtain ⟨f,g⟩ := fg
    simp only [value]
    rw [Finset.sum_add_distrib,outer_sum (charge i j f) (charge m n g),
      charge_sum a,charge_sum b,ih]

private theorem eval_at (i j m n : ℕ) (U V : Side) (t : Tariff) :
    value (fun f => charge i j f U) (fun g => charge m n g V) t=
      if shape i j U ∧ shape m n V then value (atKeys U) (atKeys V) t else 0 := by
  induction t with
  | nil => simp [value]
  | cons fg t ih =>
    obtain ⟨f,g⟩ := fg
    simp only [value,ih]
    by_cases a : shape i j U
    · by_cases b : shape m n V <;> simp [charge,a,b]
    · simp [charge,a]

theorem priced.total {t : Tariff} (p : priced q i j m n t)
    (a : j ≤ i) (b : n ≤ m) :
    block q i j m n=value (bill i j) (bill m n) t := by
  rw [block,← eval_sum a b]
  refine Finset.sum_congr rfl ?_
  rintro ⟨U,V⟩ _
  change fixed q i j m n U V=value (fun f => charge i j f U) (fun g => charge m n g V) t
  rw [eval_at,fixed]
  by_cases w : shape i j U ∧ shape m n V
  · simp only [ite_eq_left w,p U V w.1 w.2]
  · simp only [ite_eq_right w]

end RF.T41.Fourteen.Rows.SixTally
