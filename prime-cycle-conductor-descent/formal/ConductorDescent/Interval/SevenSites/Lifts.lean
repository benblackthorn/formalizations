module

public import ConductorDescent.Interval.SevenSites.Word

/-!
# Compatible reductions of the six heights
-/

public section

/-- Three unmarked heights in a completed row. -/
abbrev ConductorDescent.Interval.Line.Triple := Fin 3 → ℤ

namespace ConductorDescent.Interval.SevenSites

/-- Include the marked slot at height zero. -/
@[expose] def Used (a b : Line.Triple) (x : ℤ) : Prop :=
  (∃ i : Option (Fin 3), i.elim 0 a = x) ∨ (∃ i : Option (Fin 3), i.elim 0 b = x)

/-- Reduction by f preserves directed differences within the row, including the mark. -/
@[expose] def Respects (a : Line.Triple) (f : ℤ → Digit) : Prop :=
  ∀ i j : Option (Fin 3), f (i.elim 0 a - j.elim 0 a) = f (i.elim 0 a) - f (j.elim 0 a)

/-- Number of unmarked slots whose heights reduce to a nonzero digit. -/
@[expose] def count (a : Line.Triple) (f : ℤ → Digit) : ℕ :=
  ∑ i, if f (a i) = 0 then 0 else 1

/-- The three unmarked heights all reduce to zero or r. -/
@[expose] def Level (a : Line.Triple) (f : ℤ → Digit) (r : Digit) : Prop :=
  ∀ i, f (a i) = 0 ∨ f (a i) = r

/-- Nonzero counts agree and a choice of row signs makes all nonzero digits equal. -/
@[expose] def Together (a b : Line.Triple) (f : ℤ → Digit) : Prop :=
  count a f = count b f ∧ ∃ r, Level a f r ∧ (Level b f r ∨ Level b f (-r))

/-- Every compatible reduction obeys the conclusion of the finite calculation. -/
@[expose] def Restricted (a b : Line.Triple) : Prop :=
  ∀ f : ℤ → Digit, f 0 = 0 → Respects a f → Respects b f → Together a b f

/-- Reduce an integer height modulo five. -/
@[expose] def residue (x : ℤ) : Digit := x

variable {a b : Line.Triple} {f : ℤ → Digit} {r : Digit} {x : ℤ}

theorem reduce_pair (h : Restricted a b) : Together a b residue := by
  have ok (c : Line.Triple) : Respects c residue := by intro i j; simp [residue]
  exact h residue (by simp [residue]) (ok a) (ok b)

theorem left_used (a b : Line.Triple) (i : Fin 3) : Used a b (a i) :=
  .inl ⟨some i,rfl⟩

theorem right_used (a b : Line.Triple) (i : Fin 3) : Used a b (b i) :=
  .inr ⟨some i,rfl⟩

/-- The digit s is zero or agrees with r up to sign. -/
@[expose] def Near (r s : Digit) : Prop := s = 0 ∨ s = r ∨ s = -r

instance (r s : Digit) : Decidable (Near r s) := by unfold Near; infer_instance

private theorem band (h : Together a b f) (hz : f 0 = 0) :
    ∃ r, ∀ x, Used a b x → Near r (f x) := by
  obtain ⟨_,r,ha,hb⟩ := h
  refine ⟨r, ?_⟩
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · cases i with
    | none => exact .inl hz
    | some i => exact (ha i).imp_right Or.inl
  cases i with
  | none => exact .inl hz
  | some i =>
    rcases hb with hb|hb
    · exact (hb i).imp_right Or.inl
    exact (hb i).imp_right Or.inr

theorem near_value (h : Together a b f) (hz : f 0 = 0)
    {t : ℤ} (ht : Used a b t) (hn : f t ≠ 0) (hx : Used a b x) : Near (f t) (f x) := by
  obtain ⟨r,ok⟩ := band h hz
  rcases (ok _ ht).resolve_left hn with e|e
  · exact e.symm ▸ ok _ hx
  rw [e]
  unfold Near at *
  rw [neg_neg]
  exact (ok _ hx).imp_right Or.symm

end ConductorDescent.Interval.SevenSites
