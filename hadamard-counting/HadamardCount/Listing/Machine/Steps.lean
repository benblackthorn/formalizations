/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Machine.Run

/-!
# One step lemma per instruction form

Each step lemma names the instruction at `pc` and gives the next configuration explicitly.
Its premises account for the range `[-V, V]` of the integers in `Instruction.ints` and require
any memory destination to lie in `A`. Jump lemmas set the next program counter, and output
lemmas update the record state. These lemmas let a proof run a block without unfolding
`step`. The simp lemmas evaluate operands and addresses.
-/

public section

namespace HadamardCount.Listing.Machine

variable {P : Program} {I : ℕ → ℤ} {V : ℕ} {A : Finset ℕ}

@[simp] theorem Operand.ints_const (I M : ℕ → ℤ) (z : ℤ) : (Operand.const z).ints I M = [z] :=
  rfl
@[simp] theorem Operand.ints_input (I M : ℕ → ℤ) (a : ℕ) :
    (Operand.input a).ints I M = [(a : ℤ), I a] := rfl
@[simp] theorem Operand.ints_memory (I M : ℕ → ℤ) (a : ℕ) :
    (Operand.memory a).ints I M = [(a : ℤ), M a] := rfl
@[simp] theorem Operand.val_const (I M : ℕ → ℤ) (z : ℤ) : (Operand.const z).val I M = z := rfl
@[simp] theorem Operand.val_input (I M : ℕ → ℤ) (a : ℕ) : (Operand.input a).val I M = I a :=
  rfl
@[simp] theorem Operand.val_memory (I M : ℕ → ℤ) (a : ℕ) : (Operand.memory a).val I M = M a :=
  rfl
@[simp] theorem Address.ints_one (M : ℕ → ℤ) (b : ℤ) (r : ℕ) :
    Address.ints M ⟨b, some r, none⟩ = [b, (r : ℤ), M r] := rfl
@[simp] theorem Address.val_one (M : ℕ → ℤ) (b : ℤ) (r : ℕ) :
    Address.val M ⟨b, some r, none⟩ = b + M r := by simp [Address.val]
@[simp] theorem Address.ints_two (M : ℕ → ℤ) (b : ℤ) (r r' : ℕ) :
    Address.ints M ⟨b, some r, some r'⟩ = [b, (r : ℤ), M r, (r' : ℤ), M r'] := rfl
@[simp] theorem Address.val_two (M : ℕ → ℤ) (b : ℤ) (r r' : ℕ) :
    Address.val M ⟨b, some r, some r'⟩ = b + M r + M r' := by simp [Address.val]

section Steps

variable {c : Config} {Q : ℕ → Config → Prop}

theorem Wp.assign {x : ℕ} {y : Operand} (hf : P[c.pc]? = some (.assign x y))
    (hw : InRange V ((x : ℤ) :: y.ints I c.mem)) (hA : x ∈ A)
    (h : Wp P I V A { c.write x (y.val I c.mem) with pc := c.pc + 1 } fun t c' => Q (t + 1) c') :
    Wp P I V A c Q :=
  Wp.cons hf hw (fun a ha => by cases ha; exact hA) (by simp [step, hf, Instruction.exec]) h

theorem Wp.compute {o : ArithOp} {x : ℕ} {y z : Operand} {v : ℤ}
    (hf : P[c.pc]? = some (.compute o x y z))
    (hv : o.apply (y.val I c.mem) (z.val I c.mem) = some v)
    (hw : InRange V ((x : ℤ) :: y.ints I c.mem ++ z.ints I c.mem ++ [v])) (hA : x ∈ A)
    (h : Wp P I V A { c.write x v with pc := c.pc + 1 } fun t c' => Q (t + 1) c') :
    Wp P I V A c Q :=
  Wp.cons hf (by simpa [Fits, InRange, Instruction.ints, hv] using hw)
    (fun a ha => by cases ha; exact hA) (by simp [step, hf, Instruction.exec, hv]) h

theorem Wp.loadInput {x a : ℕ} {e : Address} (hf : P[c.pc]? = some (.loadInput x e))
    (ha : e.val c.mem = a) (hw : InRange V ((x : ℤ) :: e.ints c.mem ++ [(a : ℤ), I a]))
    (hA : x ∈ A) (h : Wp P I V A { c.write x (I a) with pc := c.pc + 1 } fun t c' => Q (t + 1) c') :
    Wp P I V A c Q :=
  Wp.cons hf (by simpa [Fits, InRange, Instruction.ints, ha] using hw)
    (fun b hb => by cases hb; exact hA) (by simp [step, hf, Instruction.exec, ha]) h

theorem Wp.load {x a : ℕ} {e : Address} (hf : P[c.pc]? = some (.load x e))
    (ha : e.val c.mem = a) (hw : InRange V ((x : ℤ) :: e.ints c.mem ++ [(a : ℤ), c.mem a]))
    (hA : x ∈ A)
    (h : Wp P I V A { c.write x (c.mem a) with pc := c.pc + 1 } fun t c' => Q (t + 1) c') :
    Wp P I V A c Q :=
  Wp.cons hf (by simpa [Fits, InRange, Instruction.ints, ha] using hw)
    (fun b hb => by cases hb; exact hA) (by simp [step, hf, Instruction.exec, ha]) h

theorem Wp.store {a : ℕ} {e : Address} {y : Operand} (hf : P[c.pc]? = some (.store e y))
    (ha : e.val c.mem = a) (hw : InRange V (e.ints c.mem ++ [(a : ℤ)] ++ y.ints I c.mem))
    (hA : a ∈ A)
    (h : Wp P I V A { c.write a (y.val I c.mem) with pc := c.pc + 1 } fun t c' => Q (t + 1) c') :
    Wp P I V A c Q :=
  Wp.cons hf (by simpa [Fits, InRange, Instruction.ints, ha] using hw)
    (fun b hb => by simp [Instruction.cell, ha] at hb; exact hb ▸ hA)
    (by simp [step, hf, Instruction.exec, ha]) h

theorem Wp.jumpIf {ρ : Comparison} {y z : Operand} {ℓ : ℕ}
    (hf : P[c.pc]? = some (.jumpIf ρ y z ℓ))
    (hw : InRange V (y.ints I c.mem ++ z.ints I c.mem ++ [(ℓ : ℤ)]))
    (h : Wp P I V A { c with pc := if ρ.holds (y.val I c.mem) (z.val I c.mem) then ℓ else c.pc + 1 }
      fun t c' => Q (t + 1) c') : Wp P I V A c Q :=
  Wp.cons hf hw (fun _ hb => by cases hb) (by simp [step, hf, Instruction.exec]) h

theorem Wp.jumpIf_pos {ρ : Comparison} {y z : Operand} {ℓ : ℕ}
    (hf : P[c.pc]? = some (.jumpIf ρ y z ℓ)) (hc : ρ.holds (y.val I c.mem) (z.val I c.mem) = true)
    (hw : InRange V (y.ints I c.mem ++ z.ints I c.mem ++ [(ℓ : ℤ)]))
    (h : Wp P I V A { c with pc := ℓ } fun t c' => Q (t + 1) c') : Wp P I V A c Q :=
  Wp.jumpIf hf hw (by simpa [hc] using h)

theorem Wp.jumpIf_neg {ρ : Comparison} {y z : Operand} {ℓ : ℕ}
    (hf : P[c.pc]? = some (.jumpIf ρ y z ℓ)) (hc : ρ.holds (y.val I c.mem) (z.val I c.mem) = false)
    (hw : InRange V (y.ints I c.mem ++ z.ints I c.mem ++ [(ℓ : ℤ)]))
    (h : Wp P I V A { c with pc := c.pc + 1 } fun t c' => Q (t + 1) c') : Wp P I V A c Q :=
  Wp.jumpIf hf hw (by simpa [hc] using h)

theorem Wp.jump {ℓ : ℕ} (hf : P[c.pc]? = some (.jump ℓ)) (hw : (ℓ : ℤ) ≤ V)
    (h : Wp P I V A { c with pc := ℓ } fun t c' => Q (t + 1) c') : Wp P I V A c Q :=
  Wp.cons hf (by simp [Fits, Instruction.ints]; omega) (fun _ hb => by cases hb)
    (by simp [step, hf, Instruction.exec]) h

theorem Wp.append {y : Operand} (hf : P[c.pc]? = some (.append y))
    (hw : InRange V (y.ints I c.mem))
    (h : Wp P I V A { c with pc := c.pc + 1, current := c.current ++ [y.val I c.mem] }
      fun t c' => Q (t + 1) c') : Wp P I V A c Q :=
  Wp.cons hf hw (fun _ hb => by cases hb) (by simp [step, hf, Instruction.exec]) h

theorem Wp.endRecord (hf : P[c.pc]? = some .endRecord)
    (h : Wp P I V A { c with pc := c.pc + 1, records := c.records ++ [c.current], current := [] }
      fun t c' => Q (t + 1) c') : Wp P I V A c Q :=
  Wp.cons hf (by intro z hz; simp [Instruction.ints] at hz) (fun _ hb => by cases hb)
    (by simp [step, hf, Instruction.exec]) h

end Steps

end HadamardCount.Listing.Machine
