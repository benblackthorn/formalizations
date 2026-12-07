/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Listing
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Size

/-!
# Runs of the machine

A run of `Runs` starts at one configuration and ends at another. Each instruction
uses integers of the given width and writes only within the specified set of cells.
`Wp` also records a property of the final configuration.

`Within` bounds the total cost and peak space of a run. `Within.trans` adds the
costs of consecutive runs. `Within.halts` gives the time, peak space and records
of a run from the initial configuration that halts with an empty current record.
-/

public section

namespace HadamardCount.Listing.Machine

variable {P : Program} {I : ℕ → ℤ} {V : ℕ} {A : Finset ℕ}

/-- The row-major index of an entry lies inside the array. -/
theorem rowIndex_lt {m n i j : ℕ} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  have h := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at h
  omega

/-! ## The cost of one instruction -/

/-- Every integer of the list lies in `[-V, V]`. -/
@[expose] def InRange (V : ℕ) (l : List ℤ) : Prop := ∀ z ∈ l, -(V : ℤ) ≤ z ∧ z ≤ V

@[simp] theorem inRange_nil : InRange V [] := by simp [InRange]

@[simp] theorem inRange_cons {z : ℤ} {l : List ℤ} :
    InRange V (z :: l) ↔ (-(V : ℤ) ≤ z ∧ z ≤ V) ∧ InRange V l := by
  simp [InRange]

/-- Every integer the instruction involves at the memory `M` lies in `[-V, V]`. -/
@[expose] def Fits (V : ℕ) (I M : ℕ → ℤ) (i : Instruction) : Prop := InRange V (i.ints I M)

theorem bits_le_of_mem {z : ℤ} {V : ℕ} (h : -(V : ℤ) ≤ z ∧ z ≤ V) : bits z ≤ bits V := by
  unfold bits
  apply Nat.size_le_size
  omega

/-- The largest unsigned word of width `W` has at most `W` bits. -/
theorem bits_pow_sub_one {W : ℕ} : bits ((2 ^ W - 1 : ℕ) : ℤ) ≤ W := by
  change (2 ^ W - 1 : ℕ).size ≤ W
  exact Nat.size_le.mpr (by have := Nat.two_pow_pos W; omega)

private theorem foldr_max_le (l : List ℕ) (b : ℕ) (h : ∀ x ∈ l, x ≤ b) :
    l.foldr max 0 ≤ b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- An instruction whose integers lie in `[-V, V]` costs at most `(bits V + 1)²`. -/
theorem cost_le {c : Config} {i : Instruction} (hf : P[c.pc]? = some i)
    (hw : Fits V I c.mem i) : cost P I c ≤ (bits V + 1) ^ 2 := by
  unfold cost width
  rw [hf]
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  apply foldr_max_le
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  exact bits_le_of_mem (hw z hz)

/-- `halt` costs `1`. -/
theorem cost_halt {c : Config} (hf : P[c.pc]? = some .halt) : cost P I c = 1 := by
  simp [cost, width, hf, Instruction.ints]

/-- An instruction whose integers lie in `[-max V B, max V B]` costs at most
`(bits V + 1)² + (bits B + 1)²`: the cost of an instruction that also involves one wide
integer of absolute value at most `B`. -/
theorem sq_bits_max_le (V B : ℕ) :
    (bits (max V B : ℕ) + 1) ^ 2 ≤ (bits V + 1) ^ 2 + (bits B + 1) ^ 2 := by
  rcases le_total V B with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

/-- A fetched instruction that fits the ordinary bound together with one wide operand. -/
theorem cost_le_wide {c : Config} {i : Instruction} {B : ℕ} (hf : P[c.pc]? = some i)
    (hw : Fits (max V B) I c.mem i) :
    cost P I c ≤ (bits V + 1) ^ 2 + (bits B + 1) ^ 2 :=
  (cost_le hf hw).trans (sq_bits_max_le V B)

/-! ## The cells an instruction writes -/

/-- The instruction's destination, if any, computed from memory `M`. A store uses
`Int.toNat` on its address. -/
@[expose] def Instruction.cell (M : ℕ → ℤ) : Instruction → Option ℕ
  | .assign x _ => some x
  | .compute _ x _ _ => some x
  | .loadInput x _ => some x
  | .load x _ => some x
  | .store e _ => some (e.val M).toNat
  | _ => none

/-- If the instruction has a computed destination, that cell lies in `A`. -/
@[expose] def WritesIn (A : Finset ℕ) (M : ℕ → ℤ) (i : Instruction) : Prop :=
  ∀ a, i.cell M = some a → a ∈ A

/-- Every memory cell of `c'` either has the state it had at `c` (the same contents, written
exactly when it was written at `c`), or lies in `A`, is written and holds an integer in
`[-V, V]`. -/
@[expose] def Agrees (A : Finset ℕ) (V : ℕ) (c c' : Config) : Prop :=
  ∀ a, (c'.mem a = c.mem a ∧ (a ∈ c'.written ↔ a ∈ c.written)) ∨
    (a ∈ A ∧ a ∈ c'.written ∧ -(V : ℤ) ≤ c'.mem a ∧ c'.mem a ≤ V)

theorem Agrees.refl (c : Config) : Agrees A V c c := fun _ => Or.inl ⟨rfl, Iff.rfl⟩

private theorem Agrees.keep {c₀ c c₁ : Config} (h : Agrees A V c₀ c) (hm : c₁.mem = c.mem)
    (hw : c₁.written = c.written) : Agrees A V c₀ c₁ := by
  intro b; rw [hm, hw]; exact h b

private theorem Agrees.update {c₀ c c₁ : Config} (h : Agrees A V c₀ c) {a : ℕ} {v : ℤ}
    (hm : c₁.mem = Function.update c.mem a v) (hw : c₁.written = insert a c.written)
    (ha : a ∈ A) (hv : -(V : ℤ) ≤ v ∧ v ≤ V) : Agrees A V c₀ c₁ := by
  intro b
  by_cases hb : b = a
  · subst hb
    exact Or.inr ⟨ha, by simp [hw], by simpa [hm] using hv⟩
  · rcases h b with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨by simp [hm, hb, h1], by simp [hw, hb, h2]⟩
    · exact Or.inr ⟨h1, by simp [hw, h2], by simpa [hm, hb] using h3⟩

private theorem Operand.val_mem_ints (I M : ℕ → ℤ) (y : Operand) : y.val I M ∈ y.ints I M := by
  cases y <;> simp [Operand.val, Operand.ints]

/-- One instruction that fits `V` and writes into `A` keeps `Agrees A V c₀`. -/
theorem Agrees.exec {c₀ c c₁ : Config} {i : Instruction} (h : Agrees A V c₀ c)
    (hx : i.exec I c = some c₁) (hw : Fits V I c.mem i) (hA : WritesIn A c.mem i) :
    Agrees A V c₀ c₁ := by
  cases i with
  | assign x y =>
    simp only [Instruction.exec, Option.some.injEq] at hx
    subst hx
    exact h.update rfl rfl (hA x rfl) (hw _ (by simp [Instruction.ints, Operand.val_mem_ints]))
  | compute o x y z =>
    simp only [Instruction.exec, Option.map_eq_some_iff] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact h.update rfl rfl (hA x rfl) (hw _ (by simp [Instruction.ints, hv]))
  | loadInput x e =>
    simp only [Instruction.exec] at hx
    split at hx
    · rename_i he
      simp only [Option.some.injEq] at hx
      subst hx
      exact h.update rfl rfl (hA x rfl) (hw _ (by simp [Instruction.ints, he]))
    · exact absurd hx (by simp)
  | load x e =>
    simp only [Instruction.exec] at hx
    split at hx
    · rename_i he
      simp only [Option.some.injEq] at hx
      subst hx
      exact h.update rfl rfl (hA x rfl) (hw _ (by simp [Instruction.ints, he]))
    · exact absurd hx (by simp)
  | store e y =>
    simp only [Instruction.exec] at hx
    split at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      exact h.update rfl rfl (hA _ rfl)
        (hw _ (by simp [Instruction.ints, Operand.val_mem_ints]))
    · exact absurd hx (by simp)
  | jumpIf ρ y z ℓ =>
    simp only [Instruction.exec, Option.some.injEq] at hx
    subst hx; exact h.keep rfl rfl
  | jump ℓ =>
    simp only [Instruction.exec, Option.some.injEq] at hx
    subst hx; exact h.keep rfl rfl
  | append y =>
    simp only [Instruction.exec, Option.some.injEq] at hx
    subst hx; exact h.keep rfl rfl
  | endRecord =>
    simp only [Instruction.exec, Option.some.injEq] at hx
    subst hx; exact h.keep rfl rfl
  | halt => simp [Instruction.exec] at hx

/-- The space pattern: a configuration that agrees with `c` outside `A`, and holds integers in
`[-V, V]` in the cells of `A` it wrote, takes at most `|A| (bits V + 1)` bits more than `c`. -/
theorem Agrees.space_le {c c' : Config} (h : Agrees A V c c') (size : ℕ) :
    space I size c' ≤ space I size c + A.card * (bits V + 1) := by
  unfold space cellBits
  suffices key : ∑ a ∈ c'.written, (bits (c'.mem a) + 1) ≤
      ∑ a ∈ c.written, (bits (c.mem a) + 1) + A.card * (bits V + 1) by omega
  let f : ℕ → ℕ := fun a =>
    (if a ∈ c.written then bits (c.mem a) + 1 else 0) + (if a ∈ A then bits V + 1 else 0)
  have hpt : ∀ a ∈ c'.written, bits (c'.mem a) + 1 ≤ f a := by
    intro a ha
    rcases h a with ⟨h1, h2⟩ | ⟨h1, -, h3⟩
    · simp only [f, h2.mp ha, ↓reduceIte, h1]
      omega
    · have := bits_le_of_mem h3
      simp only [f, h1, ↓reduceIte]
      omega
  have hsub : c'.written ⊆ c.written ∪ A := by
    intro a ha
    rcases h a with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact Finset.mem_union_left _ (h2.mp ha)
    · exact Finset.mem_union_right _ h1
  calc ∑ a ∈ c'.written, (bits (c'.mem a) + 1)
      ≤ ∑ a ∈ c.written ∪ A, f a :=
        (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset hsub)
    _ = ∑ a ∈ c.written, (bits (c.mem a) + 1) + A.card * (bits V + 1) := by
        simp only [f, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
          Finset.union_inter_cancel_right, Finset.sum_const, smul_eq_mul]
        ring

/-- The run keeps the current record and the completed records. -/
@[expose] def PreservesRecord (c d : Config) : Prop :=
  d.current = c.current ∧ d.records = c.records

theorem PreservesRecord.trans {a b c : Config} (hab : PreservesRecord a b)
    (hbc : PreservesRecord b c) : PreservesRecord a c :=
  ⟨hbc.1.trans hab.1, hbc.2.trans hab.2⟩

/-! ## Runs of one width -/

/-- `Runs P I V A c k c'`: from `c` the machine runs `k` instructions and reaches `c'`; every
integer each of them involves lies in `[-V, V]`, and each writes, if at all, into a memory
cell of `A`. -/
inductive Runs (P : Program) (I : ℕ → ℤ) (V : ℕ) (A : Finset ℕ) : Config → ℕ → Config → Prop
  | refl (c : Config) : Runs P I V A c 0 c
  | cons {c c₁ c' : Config} {k : ℕ} {i : Instruction} : P[c.pc]? = some i → Fits V I c.mem i →
      WritesIn A c.mem i → Machine.step P I c = some c₁ → Runs P I V A c₁ k c' →
      Runs P I V A c (k + 1) c'

theorem Runs.trans {c c' c'' : Config} {k k' : ℕ} (h : Runs P I V A c k c')
    (h' : Runs P I V A c' k' c'') : Runs P I V A c (k + k') c'' := by
  induction h with
  | refl => simpa using h'
  | cons hf hw hA hs _ ih => rw [Nat.add_right_comm]; exact .cons hf hw hA hs (ih h')

theorem next_of_step {c c₁ : Config} (h : step P I c = some c₁) : next P I c = c₁ := by
  simp [next, h]

theorem exec_of_step {c c₁ : Config} {i : Instruction} (hf : P[c.pc]? = some i)
    (hs : step P I c = some c₁) : i.exec I c = some c₁ := by
  simpa [step, hf] using hs

/-- `k + j` steps from `c` are `j` steps from the configuration after `k`. -/
theorem iterate_shift (c : Config) (k j : ℕ) :
    (next P I)^[k + j] c = (next P I)^[j] ((next P I)^[k] c) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem Runs.iterate {c c' : Config} {k : ℕ} (h : Runs P I V A c k c') :
    (next P I)^[k] c = c' := by
  induction h with
  | refl => rfl
  | cons _ _ _ hs _ ih => rw [Function.iterate_succ_apply, next_of_step hs, ih]

theorem Runs.defined {c c' : Config} {k : ℕ} (h : Runs P I V A c k c') :
    ∀ j < k, step P I ((next P I)^[j] c) ≠ none := by
  induction h with
  | refl => intro j hj; omega
  | cons _ _ _ hs _ ih =>
    intro j hj
    rcases j with _ | j
    · simp [hs]
    · rw [Function.iterate_succ_apply, next_of_step hs]; exact ih j (by omega)

theorem Runs.cost_sum {c c' : Config} {k : ℕ} (h : Runs P I V A c k c') :
    ∑ j ∈ Finset.range k, cost P I ((next P I)^[j] c) ≤ k * (bits V + 1) ^ 2 := by
  induction h with
  | refl => simp
  | cons hf hw _ hs _ ih =>
    rw [Finset.sum_range_succ']
    have hc := cost_le (P := P) (I := I) hf hw
    simp only [Function.iterate_succ_apply, next_of_step hs, Function.iterate_zero_apply]
    rw [Nat.succ_mul]
    omega

/-- Every configuration of a run agrees with its start outside `A`. -/
theorem Runs.agrees {c c' : Config} {k : ℕ} (h : Runs P I V A c k c') :
    ∀ j ≤ k, Agrees A V c ((next P I)^[j] c) := by
  suffices key : ∀ c₀, Agrees A V c₀ c → ∀ j ≤ k, Agrees A V c₀ ((next P I)^[j] c) from
    key c (Agrees.refl c)
  induction h with
  | refl => intro c₀ h0 j hj; rw [Nat.le_zero.mp hj]; exact h0
  | cons hf hw hA hs _ ih =>
    intro c₀ h0 j hj
    rcases j with _ | j
    · exact h0
    · rw [Function.iterate_succ_apply, next_of_step hs]
      exact ih c₀ (h0.exec (exec_of_step hf hs) hw hA) j (by omega)

/-! ## Runs with a cost sum and a space bound -/

/-- A run retains each cell outside its write set. -/
theorem Runs.mem_eq_of_notMem {c c' : Config} {k : ℕ} (h : Runs P I V A c k c')
    {a : ℕ} (ha : a ∉ A) : c'.mem a = c.mem a := by
  have he := h.agrees k le_rfl a
  rw [h.iterate] at he
  exact (he.resolve_right fun hw => ha hw.1).1

/-- From `c` the `k` steps to `c'` are defined, they cost at most `T` bit operations in all,
and each configuration from `c` to `c'`, both included, takes at most `S` bits with the first
`size` input cells. -/
structure Within (P : Program) (I : ℕ → ℤ) (size : ℕ) (c : Config) (k T S : ℕ) (c' : Config) :
    Prop where
  reach : (next P I)^[k] c = c'
  defined : ∀ j < k, step P I ((next P I)^[j] c) ≠ none
  time_le : ∑ j ∈ Finset.range k, cost P I ((next P I)^[j] c) ≤ T
  space_le : ∀ j ≤ k, space I size ((next P I)^[j] c) ≤ S

variable {size : ℕ}

/-- One defined step with a cost bound and a space bound at both endpoints. -/
theorem Within.single {c c' : Config} {T S : ℕ} (hs : step P I c = some c')
    (hT : cost P I c ≤ T) (hS : space I size c ≤ S) (hS' : space I size c' ≤ S) :
    Within P I size c 1 T S c' := by
  refine ⟨by simpa using next_of_step hs, ?_, by simpa using hT, ?_⟩
  · intro j hj
    have : j = 0 := by omega
    simp [this, hs]
  · intro j hj
    rcases j with _ | j
    · simpa using hS
    · have : j = 0 := by omega
      simpa [this, next_of_step hs] using hS'

/-- Runs one after another: the costs add up, and the space bound holds throughout. -/
theorem Within.trans {c c' c'' : Config} {k k' T T' S : ℕ} (h : Within P I size c k T S c')
    (h' : Within P I size c' k' T' S c'') : Within P I size c (k + k') (T + T') S c'' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iterate_shift, h.reach, h'.reach]
  · intro j hj
    by_cases hjk : j < k
    · exact h.defined j hjk
    · obtain ⟨j', rfl⟩ : ∃ j', j = k + j' := ⟨j - k, by omega⟩
      rw [iterate_shift, h.reach]; exact h'.defined j' (by omega)
  · rw [Finset.sum_range_add]
    have e : ∑ j ∈ Finset.range k', cost P I ((next P I)^[k + j] c) =
        ∑ j ∈ Finset.range k', cost P I ((next P I)^[j] c') := by
      apply Finset.sum_congr rfl; intro j _; rw [iterate_shift, h.reach]
    rw [e]
    exact Nat.add_le_add h.time_le h'.time_le
  · intro j hj
    by_cases hjk : j ≤ k
    · exact h.space_le j hjk
    · obtain ⟨j', rfl⟩ : ∃ j', j = k + j' := ⟨j - k, by omega⟩
      rw [iterate_shift, h.reach]; exact h'.space_le j' (by omega)

/-- Suppose the run uses instruction integers in `[-V, V]` and writes only into `A`.
If the initial space plus `|A| (bits V + 1)` is at most `S`, the run stays within `S` bits.
The cost is at most `(bits V + 1)²` per instruction. -/
theorem Runs.within {c c' : Config} {k S : ℕ} (h : Runs P I V A c k c')
    (hS : space I size c + A.card * (bits V + 1) ≤ S) :
    Within P I size c k (k * (bits V + 1) ^ 2) S c' :=
  ⟨h.iterate, h.defined, h.cost_sum, fun j hj => ((h.agrees j hj).space_le size).trans hS⟩

/-- A run from the start to `halt` with the current record empty: the run halts there, its
time is at most `T + 1` (the `halt` costs `1`), its space at most `S`, and its records are
those of the last configuration. -/
theorem Within.halts {k T S : ℕ} {c : Config} (h : Within P I size Config.init k T S c)
    (hh : P[c.pc]? = some .halt) (hc : c.current = []) :
    HaltsAt P I k ∧ time P I k ≤ T + 1 ∧ peakSpace P I size k ≤ S ∧
      records P I k = c.records := by
  have e : configAt P I k = c := h.reach
  refine ⟨⟨h.defined, by rw [e]; exact hh, by rw [e]; exact hc⟩, ?_, ?_, by rw [records, e]⟩
  · unfold time
    rw [Finset.sum_range_succ, e, cost_halt hh]
    exact Nat.add_le_add_right h.time_le 1
  · exact Finset.sup_le fun j hj => h.space_le j (by simpa [Nat.lt_succ_iff] using hj)

/-- Executing `halt` stops execution. The current record determines whether the run halts. -/
theorem step_halt {c : Config} (hf : P[c.pc]? = some .halt) : step P I c = none := by
  simp [step, hf, Instruction.exec]

/-- The run halts at one step at most. -/
theorem HaltsAt.unique {k k' : ℕ} (h : HaltsAt P I k) (h' : HaltsAt P I k') : k = k' := by
  rcases Nat.lt_trichotomy k k' with hk | hk | hk
  · exact absurd (step_halt h.2.1) (h'.1 k hk)
  · exact hk
  · exact absurd (step_halt h'.2.1) (h.1 k' hk)

/-! ## Forward proofs -/

/-- `Wp P I V A c Q`: from `c` the machine runs some `k` instructions to a configuration `c'`
with `Q k c'`, each involving only integers in `[-V, V]` and writing only into cells of
`A`. -/
@[expose] def Wp (P : Program) (I : ℕ → ℤ) (V : ℕ) (A : Finset ℕ) (c : Config)
    (Q : ℕ → Config → Prop) : Prop :=
  ∃ k c', Runs P I V A c k c' ∧ Q k c'

section WpRules

variable {c : Config} {Q : ℕ → Config → Prop}

theorem Wp.done (h : Q 0 c) : Wp P I V A c Q := ⟨0, c, .refl c, h⟩

theorem Wp.bind {R : ℕ → Config → Prop} (h : Wp P I V A c R)
    (k : ∀ t c', R t c' → Wp P I V A c' fun t' c'' => Q (t + t') c'') : Wp P I V A c Q := by
  obtain ⟨t, c', hr, hR⟩ := h
  obtain ⟨t', c'', hr', hQ⟩ := k t c' hR
  exact ⟨t + t', c'', hr.trans hr', hQ⟩

theorem Wp.mono {R : ℕ → Config → Prop} (h : Wp P I V A c R) (k : ∀ t c', R t c' → Q t c') :
    Wp P I V A c Q := by
  obtain ⟨t, c', hr, hR⟩ := h
  exact ⟨t, c', hr, k t c' hR⟩

/-- One instruction, then the rest. -/
theorem Wp.cons {c₁ : Config} {i : Instruction} (hf : P[c.pc]? = some i)
    (hw : Fits V I c.mem i) (hA : WritesIn A c.mem i) (hs : step P I c = some c₁)
    (h : Wp P I V A c₁ fun t c' => Q (t + 1) c') : Wp P I V A c Q := by
  obtain ⟨t, c', hr, hQ⟩ := h
  exact ⟨t + 1, c', .cons hf hw hA hs hr, hQ⟩

end WpRules

end HadamardCount.Listing.Machine
