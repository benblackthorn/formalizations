module

public import BooleanParity

public section

namespace AntipodalParity

/-- One signed coefficient attached to two orientation bits. -/
structure Edge where
  /-- The coefficient before applying the orientation sign. -/
  coefficient : ℤ
  /-- The first orientation bit. -/
  i : ℕ
  /-- The second orientation bit. -/
  j : ℕ

/-- A sum of signed terms in one lag coordinate. -/
abbrev Row := List Edge
/-- A list of lag equations. -/
abbrev System := List Row

/-- Whether the two orientation bits give this term a negative sign. -/
@[expose] def flips (x : ℕ → Bool) (e : Edge) : Bool := xor (x e.i) (x e.j)

/-- Evaluate a row at the chosen orientation bits. -/
@[expose] def signed (x : ℕ → Bool) (r : Row) : ℤ :=
  (r.map fun e => if flips x e then -e.coefficient else e.coefficient).sum

/-- The row evaluated with every orientation bit zero. -/
@[expose] def base (r : Row) : ℤ := (r.map Edge.coefficient).sum

private def charge (x : ℕ→Bool) (r : Row) : ℤ :=
  (r.map fun e => if flips x e then e.coefficient else 0).sum

private theorem signed_eq (x : ℕ→Bool) (r : Row) :
    signed x r=base r-2*charge x r := by
  induction r with
  | nil => simp [signed,base,charge]
  | cons e r ih =>
    change (if flips x e then -e.coefficient else e.coefficient) + signed x r =
      e.coefficient + base r - 2*((if flips x e then e.coefficient else 0)+charge x r)
    rw [ih]
    split <;> ring

/-- Encode zero modulo four for an unflipped edge and minus the coefficient for a flipped edge. -/
@[expose] def edgeBits (v : ℕ→Poly) (e : Edge) : Bits :=
  constBits (-e.coefficient : ZMod 4) (plus (v e.i) (v e.j))

/-- The two bit polynomials for a row's sign correction. -/
@[expose] def lowerBits (v : ℕ→Poly) : Row→Bits
  | [] => ([],[])
  | e::r => plusBits (edgeBits v e) (lowerBits v r)

/-- Encode base divided by two minus the flip charge, modulo four. For an even base this is
half the signed row. -/
@[expose] def rowBits (v : ℕ→Poly) (r : Row) : Bits :=
  plusBits (constBits ((base r / 2 : ℤ) : ZMod 4) [0]) (lowerBits v r)

private theorem value_charge (x : ℕ→Bool) (v : ℕ→Poly) (hv : ∀ i, value x (v i)=bit (x i))
    (r : Row) : bitValue x (lowerBits v r) = -(charge x r : ZMod 4) := by
  induction r with
  | nil => simp [lowerBits,bitValue,charge,liftBit,value]
  | cons e r ih =>
    change bitValue x (plusBits (edgeBits v e) (lowerBits v r)) =
      -((if flips x e then e.coefficient else 0 : ℤ) + charge x r : ℤ)
    rw [bitValue_plus, ih]
    unfold edgeBits
    rw [bitValue_const,value_plus,hv,hv]
    unfold flips
    generalize x e.i = a
    generalize x e.j = b
    have hb : ∀ a b : Bool, liftBit (bit a + bit b) = (if xor a b then 1 else 0) := by decide
    rw [hb]
    cases a <;> cases b <;> simp <;> ring

theorem row_zero (x : ℕ→Bool) (v : ℕ→Poly) (hv : ∀ i, value x (v i)=bit (x i))
    {r : Row} (h : signed x r=0) :
    value x (rowBits v r).1=0 ∧ value x (rowBits v r).2=0 := by
  apply zero_bits
  rw [rowBits,bitValue_plus,bitValue_const,value_one,value_charge x v hv]
  rw [signed_eq] at h
  have hc : base r / 2 = charge x r := by omega
  rw [hc,show liftBit 1=1 by decide]
  ring

/-- Read a polynomial by index, using zero outside the list. -/
@[expose] def lookup (p : List Poly) (i : ℕ) : Poly := p[i]?.getD []

private theorem lookup_zero (x : ℕ→Bool) {ps : List Poly}
    (h : ∀ f ∈ ps, value x f=0) (i : ℕ) : value x (lookup ps i)=0 := by
  unfold lookup
  cases he : ps[i]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? he)

/-- Add the specified polynomials over the two-element field. -/
@[expose] def addRows (ps : List Poly) (indices : List ℕ) : Poly :=
  indices.foldr (fun i p => plus (lookup ps i) p) []

private theorem addRows_zero (x : ℕ→Bool) {ps : List Poly}
    (h : ∀ f ∈ ps, value x f=0) (ids : List ℕ) : value x (addRows ps ids)=0 := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    change value x (plus (lookup ps i) (addRows ps ids))=0
    simp [lookup_zero x h,ih]

/-- A pivot expression and the equations that certify it. -/
structure Substitution where
  /-- The polynomial proposed for the pivot variable. -/
  expression : Poly
  /-- Indices of the equations used to derive the pivot. -/
  equations : List ℕ

/-- Read the polynomial for an orientation bit after elimination. -/
@[expose] def substitutions (ss : List Substitution) (i : ℕ) : Poly :=
  (ss[i]?.map Substitution.expression).getD (var i)

/-- Check a pivot against the stated combination of equations. -/
@[expose] def pivotCheck (ls : List Poly) (ss : List Substitution) (i : ℕ) : Bool :=
  let s := ss[i]?.getD ⟨var i,[]⟩
  (plus (plus (var i) s.expression) (addRows ls s.equations)).isEmpty

private theorem substitutions_sound (x : ℕ→Bool) (ls : List Poly) (ss : List Substitution)
    (h : ∀ f ∈ ls, value x f=0)
    (ok : (List.range ss.length).all (pivotCheck ls ss)=true) (i : ℕ) :
    value x (substitutions ss i) = bit (x i) := by
  by_cases hi : i < ss.length
  · have e := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    simp only [pivotCheck,List.getElem?_eq_getElem hi,Option.getD_some,List.isEmpty_iff] at e
    have eqn := congrArg (value x) e
    simp only [value_plus, value_var, addRows_zero x h, add_zero] at eqn
    have hh := (by decide : ∀ a b : F, a+b=0 → b=a) _ _ eqn
    simpa only [substitutions,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some] using hh
  · simp [substitutions,List.getElem?_eq_none (by omega : ss.length ≤ i)]

/-- An equation multiplied by one monomial in the certificate. -/
structure Term where
  /-- The index of the equation to multiply. -/
  equation : ℕ
  /-- The multiplier encoded as a mask. -/
  monomial : ℕ

/-- Sum the specified monomial multiples of the equations. -/
@[expose] def combination (ps : List Poly) : List Term → Poly
  | [] => []
  | t::ts => plus (times [t.monomial] (lookup ps t.equation)) (combination ps ts)

private theorem combination_zero (x : ℕ→Bool) {ps : List Poly}
    (h : ∀ f ∈ ps, value x f=0) (ts : List Term) : value x (combination ps ts)=0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [combination,lookup_zero x h,ih]

/-- Check each substitution against the low-bit equations. The specified monomial multiples of
the substituted high-bit equations must sum to one. -/
@[expose] def verify (rows : System) (ss : List Substitution) (ts : List Term) : Bool :=
  (List.range ss.length).all (pivotCheck (rows.map (fun r => (rowBits var r).1)) ss) &&
  (plus (combination (rows.map (fun r => (rowBits (substitutions ss) r).2)) ts) [0]).isEmpty

theorem no_signs {rows : System} {ss : List Substitution} {ts : List Term}
    (cert : verify rows ss ts=true) : ¬ ∃ x, ∀ r ∈ rows, signed x r=0 := by
  rintro ⟨x,h⟩
  unfold verify at cert
  simp only [Bool.and_eq_true] at cert
  obtain ⟨hp,hq⟩ := cert
  have lows : ∀ f ∈ rows.map (fun r => (rowBits var r).1), value x f=0 := by
    intro f hf
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
    exact (row_zero x var (value_var x) (h r hr)).1
  have hs := substitutions_sound x _ ss lows hp
  have highs : ∀ f ∈ rows.map (fun r => (rowBits (substitutions ss) r).2), value x f=0 := by
    intro f hf
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
    exact (row_zero x _ hs (h r hr)).2
  have contradiction := congrArg (value x) (List.isEmpty_iff.mp hq)
  simp only [value_plus, combination_zero x highs, value_one, zero_add] at contradiction
  exact one_ne_zero contradiction

end AntipodalParity
