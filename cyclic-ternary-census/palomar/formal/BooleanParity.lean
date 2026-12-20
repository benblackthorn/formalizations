module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring

public section

/-! Square-free polynomials over the two-element field and the two low bits of a signed sum. -/

namespace AntipodalParity

/-- A square-free polynomial represented by its monomial masks. -/
abbrev Poly := List ℕ
/-- The two-element residue field. -/
abbrev F := ZMod 2

/-- The residue of a Boolean bit. -/
@[expose] def bit (b : Bool) : F := if b then 1 else 0

/-- A monomial is the product of the variables in a binary mask. -/
@[expose] noncomputable def mon (x : ℕ → Bool) (m : ℕ) : F := by
  classical
  exact if ∀ i, m.testBit i = true → x i = true then 1 else 0

/-- The sum of the evaluated monomials. -/
@[expose] noncomputable def value (x : ℕ → Bool) (P : Poly) : F := (P.map (mon x)).sum

/-- The polynomial containing one variable. -/
@[expose] def var (i : ℕ) : Poly := [2^i]

private theorem mon_or (x : ℕ → Bool) (m n : ℕ) :
    mon x (m ||| n) = mon x m * mon x n := by
  classical
  have h : (∀ i, (m ||| n).testBit i = true → x i = true) ↔
      (∀ i, m.testBit i = true → x i = true) ∧ (∀ i, n.testBit i = true → x i = true) := by
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · intro h
      exact ⟨fun i hi => h i (.inl hi),fun i hi => h i (.inr hi)⟩
    · rintro ⟨hm,hn⟩ i (hi | hi)
      · exact hm i hi
      · exact hn i hi
  unfold mon
  rw [h]
  split_ifs <;> simp_all

theorem value_one (x : ℕ → Bool) : value x [0]=1 := by
  classical
  simp [value,mon]

@[simp] theorem value_var (x : ℕ → Bool) (i : ℕ) : value x (var i)=bit (x i) := by
  classical
  simp [value,var,mon,Nat.testBit_two_pow,bit]

private theorem two_equal (x : F) : x+x=0 := (by decide : ∀ t : F, t+t=0) x

/-- Toggle one monomial in a polynomial over the two-element field. -/
@[expose] def toggle (m : ℕ) (p : Poly) : Poly := if m ∈ p then p.erase m else m::p

private theorem value_toggle (x : ℕ → Bool) (m : ℕ) (p : Poly) :
    value x (toggle m p) = mon x m + value x p := by
  unfold toggle
  split
  · next h =>
      have hv := ((List.perm_cons_erase h).map (mon x)).sum_eq
      change value x p = mon x m + value x _ at hv
      rw [hv,← add_assoc,two_equal,zero_add]
  · simp [value]

/-- Add two square-free polynomials. -/
@[expose] def plus : Poly → Poly → Poly
  | [], q => q
  | m::p, q => toggle m (plus p q)

@[simp] theorem value_plus (x : ℕ → Bool) (p q : Poly) :
    value x (plus p q)=value x p + value x q := by
  induction p with
  | nil => simp [plus,value]
  | cons m p ih =>
    change value x (toggle m (plus p q)) = mon x m + value x p + value x q
    rw [value_toggle, ih, add_assoc]

/-- Multiply a polynomial by a single monomial. -/
@[expose] def timesMon (m : ℕ) : Poly → Poly
  | [] => []
  | n::p => toggle (m ||| n) (timesMon m p)

private theorem value_timesMon (x : ℕ → Bool) (m : ℕ) (p : Poly) :
    value x (timesMon m p)=mon x m * value x p := by
  induction p with
  | nil => simp [timesMon,value]
  | cons n p ih =>
    change value x (toggle (m ||| n) (timesMon m p)) = mon x m * (mon x n + value x p)
    rw [value_toggle, ih, mon_or, mul_add]

/-- Multiply two square-free polynomials. -/
@[expose] def times : Poly → Poly → Poly
  | [], _ => []
  | m::p, q => plus (timesMon m q) (times p q)

@[simp] theorem value_times (x : ℕ → Bool) (p q : Poly) :
    value x (times p q)=value x p * value x q := by
  induction p with
  | nil => simp [times,value]
  | cons m p ih =>
    change value x (plus (timesMon m q) (times p q)) = (mon x m + value x p) * value x q
    rw [value_plus, value_timesMon, ih, add_mul]

/-- Polynomials for the low and high bits of a residue modulo four. -/
abbrev Bits := Poly × Poly

/-- Add two residues modulo four, including the carry. -/
@[expose] def plusBits (a b : Bits) : Bits :=
  (plus a.1 b.1, plus (plus a.2 b.2) (times a.1 b.1))

/-- Lift a residue modulo two to its representative modulo four. -/
@[expose] def liftBit (t : F) : ZMod 4 := t.val

/-- Evaluate the low and high bit polynomials as a residue modulo four. -/
@[expose] noncomputable def bitValue (x : ℕ → Bool) (u : Bits) : ZMod 4 :=
  liftBit (value x u.1) + 2*liftBit (value x u.2)

theorem bitValue_plus (x : ℕ → Bool) (a b : Bits) :
    bitValue x (plusBits a b)=bitValue x a+bitValue x b := by
  simp only [bitValue,plusBits,value_plus,value_times]
  exact (by decide : ∀ w y z t : F,
    liftBit (w+z) + 2*liftBit (y+t+w*z) =
    (liftBit w+2*liftBit y) + (liftBit z+2*liftBit t)) _ _ _ _

/-- Multiply a monomial polynomial by a residue modulo four. -/
@[expose] def constBits (c : ZMod 4) (t : Poly) : Bits :=
  (if c.val.testBit 0 then t else [],if c.val.testBit 1 then t else [])

theorem bitValue_const (x : ℕ→Bool) (c : ZMod 4) (t : Poly) :
    bitValue x (constBits c t)=c*liftBit (value x t) := by
  simp only [bitValue, constBits, apply_ite (value x)]
  exact (by decide : ∀ a : ZMod 4, ∀ v : F,
    liftBit (if a.val.testBit 0 then v else 0) +
    2*liftBit (if a.val.testBit 1 then v else 0) = a*liftBit v) c _

theorem zero_bits (x : ℕ→Bool) (u : Bits) (h : bitValue x u=0) :
    value x u.1=0 ∧ value x u.2=0 :=
  (by decide : ∀ t z : F, liftBit t+2*liftBit z=0 → t=0 ∧ z=0) _ _ h

end AntipodalParity
