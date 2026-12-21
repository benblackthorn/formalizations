module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import PEField

public section
noncomputable section

/-! # Sampling ordered tuples and designating one entry -/

section

open Classical

namespace PolylogExtractors

namespace Ordered

open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {j n d t : ℕ}

/-- An ordered tuple of distinct elements, all in the prescribed set. -/
@[expose] def valid (s : Finset X) (u : Fin j → X) : Prop :=
  Function.Injective u ∧ ∀ i, u i ∈ s

/-- Sum a weight over the ordered tuples. -/
@[expose] def total (s : Finset X) (f : (Fin j → X) → ℝ) :=
  ∑ u, if valid s u then f u else 0

theorem entries (s : Finset X) (j : ℕ) :
    (univ.filter (fun u : Fin j → X => valid s u)).card = s.card.descFactorial j := by
  let es : {u : Fin j → X // valid s u} ≃ (Fin j ↪ s) := {
    toFun := fun u => ⟨fun i => ⟨u.val i,u.property.2 i⟩,fun _ _ e =>
      u.property.1 (congrArg Subtype.val e)⟩
    invFun := fun t => ⟨fun i => (t i).val,fun _ _ e => t.injective (Subtype.ext e),
      fun i => (t i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype,Fintype.card_congr es,Fintype.card_embedding_eq,
    Fintype.card_coe,Fintype.card_fin]

theorem constant (s : Finset X) (j : ℕ) (c : ℝ) :
    total s (fun _ : Fin j → X => c) = s.card.descFactorial j*c := by
  rw [total,← sum_filter,sum_const,nsmul_eq_mul,entries]

theorem filtered (s : Finset X) (P : X → Prop) [DecidablePred P] (j : ℕ) :
    total s (fun u : Fin j → X => if ∀ i, P (u i) then 1 else 0) =
      ((s.filter P).card.descFactorial j : ℝ) := by
  rw [← mul_one (((s.filter P).card.descFactorial j):ℝ),← constant]
  apply sum_congr rfl
  intro u _
  simp only [valid,mem_filter,forall_and]
  by_cases h : Function.Injective u ∧ ∀ i, u i ∈ s
  · simp [h.1,h.2]
  simp [← and_assoc,h]

omit [Fintype X] in
theorem insert (s : Finset X) (k : Fin (j+1)) (x : X) (u : Fin j → X) :
    valid s (k.insertNth (α := fun _ => X) x u) ↔
      x ∈ s ∧ valid s u ∧ ∀ i, u i ≠ x := by
  let a := k.insertNth (α := fun _ => X) x u
  have i : a k = x := Fin.insertNth_apply_same _ _ _
  have t (r) : a (k.succAbove r) = u r := Fin.insertNth_apply_succAbove _ _ _ _
  constructor
  · intro e
    refine ⟨i ▸ (show a k ∈ s from e.2 k),⟨?_,?_⟩,?_⟩
    · intro h l g
      apply Fin.succAbove_right_injective (p := k)
      exact e.1 ((t h).trans (g.trans (t l).symm))
    · intro h
      rw [← t]
      exact e.2 _
    · exact fun h g => k.succAbove_ne h (e.1 ((t h).trans (g.trans i.symm)))
  rintro ⟨e,g,h⟩
  change valid s a
  constructor
  · change ∀ b c, a b = a c → b = c
    rw [Fin.forall_iff_succAbove k]
    constructor
    · rw [Fin.forall_iff_succAbove k]
      exact ⟨fun _ => rfl, fun z v => False.elim (h z
        ((t z).symm.trans (v.symm.trans i)))⟩
    intro b
    rw [Fin.forall_iff_succAbove k]
    exact ⟨fun v => False.elim (h b ((t b).symm.trans (v.trans i))),
      fun c v => congrArg _ (g.1 ((t b).symm.trans (v.trans (t c))))⟩
  exact (Fin.forall_iff_succAbove k).mpr ⟨i.symm ▸ e,fun z => (t z).symm ▸ g.2 z⟩

theorem split (s : Finset X) (k : Fin (j+1)) (f : (Fin (j+1) → X) → ℝ) :
    total s f = ∑ x, ∑ u : Fin j → X,
      if x ∈ s ∧ valid s u ∧ ∀ i, u i ≠ x then f (k.insertNth x u) else 0 := by
  rw [total,← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => X) k),Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply,insert]

end Ordered
end PolylogExtractors

end

/-! ## Coordinates of products by an explicit reduction of exponents -/

section

open Classical

namespace PolylogExtractors

namespace Tower

open Finset Polynomial

variable {j : ℕ}

/-- Contributions at one coordinate from a monomial below the wraparound point. -/
@[expose] def unitBit (d i : ℕ) : ZMod 2 := if d = i then 1 else 0

/-- Reduce an exponent modulo the order first. Each monomial then contributes
    to at most two entries of the product. -/
theorem power_bit (j d : ℕ) (i : Fin (deg j)) :
    let u := d % (3*q j)
    bits j (alpha j ^ d) i =
      if u < deg j then unitBit u i else
        unitBit (u - deg j) i + unitBit (u - q j) i := by
  intro u
  rw [reduce]
  split
  · next he => exact coordinate _ he _
  next he =>
    have hu : u < 3*q j := Nat.mod_lt _ (Nat.mul_pos (by decide) (pos j))
    have hj := pos j
    have hh : u - deg j + q j = u - q j := by unfold deg at *; omega
    have t : alpha j ^ u = alpha j ^ (u-deg j) + alpha j ^ (u-q j) := by
      calc
        _ = alpha j ^ (u-deg j+deg j) := by rw [Nat.sub_add_cancel (le_of_not_gt he)]
        _ = _ := by rw [pow_add,top,mul_add,mul_one,← pow_add,hh]
    rw [t,map_add,Pi.add_apply,coordinate _ (by unfold deg at *; omega),
      coordinate _ (by unfold deg at *; omega)]
    rfl

theorem bit_sum {ι : Type} [Fintype ι] (f : ι → K j) (i : Fin (deg j)) :
    bits j (∑ a, f a) i = ∑ a, bits j (f a) i := by
  rw [map_sum]
  exact Finset.sum_apply _ _ _

theorem bit_smul (c : ZMod 2) (x : K j) (i : Fin (deg j)) :
    bits j (c • x) i = c * bits j x i := by
  rw [map_smul]
  rfl

theorem product_bit (x y : K j) (k : Fin (deg j)) :
    bits j (x*y) k = ∑ a : Fin (deg j), ∑ b : Fin (deg j),
      bits j x a * (bits j y b * bits j (alpha j ^ (a.val+b.val)) k) := by
  conv => lhs; rw [expand x,expand y]
  rw [sum_mul,bit_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum,bit_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,← pow_add,bit_smul,bit_smul]

theorem val_sum {ι : Type} [Fintype ι] (f : ι → ZMod 2) :
    (∑ i, f i).val = (∑ i, (f i).val)%2 := by
  rw [← ZMod.val_natCast,Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val]

/-- Little-endian encoding of a field element. -/
@[expose] def encoded {j : ℕ} (x : K j) := number (bits j x)

theorem repr_bound (x : K j) : encoded x < 2^deg j := Place.number_bound _

end Tower
end PolylogExtractors

end

/-! ## Programs for binary coordinates, sums and multiplication -/

section

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

open Tower

variable {j : X → ℕ} {a b : (x : X) → K (j x)}

namespace Program

theorem bitPlus {u z : X → ZMod 2}
    (p : Program n v (fun x => (u x).val)) (d : Program n v (fun x => (z x).val)) :
    Program n v (fun x => (u x + z x).val) :=
  ((p.add d).mod (.const 2)).agree fun _ => (ZMod.val_add _ _).symm

theorem bitTimes {u z : X → ZMod 2}
    (p : Program n v (fun x => (u x).val)) (d : Program n v (fun x => (z x).val)) :
    Program n v (fun x => (u x * z x).val) :=
  ((p.mul d).mod (.const 2)).agree fun _ => (ZMod.val_mul _ _).symm

theorem bitSum (s : Small n v r) {u : (x : X) → Fin (r x) → ZMod 2}
    (p : Program (fun z : Steps r => n z.1) (indexed v r)
      fun z => (u z.1 z.2).val) :
    Program n v (fun x => (∑ i, u x i).val) :=
  ((finSum s (q := fun x i => (u x i).val) p).mod (.const 2)).agree fun _ => (val_sum _).symm

theorem unit (a : Program n v f) (b : Program n v g) :
    Program n v (fun x => (unitBit (f x) (g x)).val) :=
  (a.chooseEQ b (.const 1) (.const 0)).agree fun x => by
    unfold unitBit
    split <;> rfl

theorem addK (degOk : Small n v (fun x => deg (j x)))
    (u : Program n v (fun x => encoded (a x))) (z : Program n v (fun x => encoded (b x))) :
    Program n v (fun x => encoded (a x + b x)) := by
  unfold encoded at *
  simp_rw [map_add]
  apply bits degOk
  simp only [Pi.add_apply]
  exact bitPlus ((u.ix (fun x => deg (j x))).bit (i := fun z => z.2) degOk.index)
    ((z.ix (fun x => deg (j x))).bit (i := fun z => z.2) degOk.index)

theorem sumK (degOk : Small n v (fun x => deg (j x))) (s : Small n v r)
    {u : (x : X) → Fin (r x) → K (j x)}
    (p : Program (fun z : Steps r => n z.1) (indexed v r) fun z => encoded (u z.1 z.2)) :
    Program n v (fun x => encoded (∑ i, u x i)) := by
  let q := fun x i => if h : i < r x then u x ⟨i,h⟩ else 0
  let st := fun x k => encoded (∑ i ∈ Finset.range k, q x i)
  have hst : Space n r st := .width degOk.b fun _ _ _ => repr_bound _
  have zero : ∀ x, 0 = st x 0 := by
    intro x
    simp [st,encoded,number]
  have e : Program n v (fun x => st x (r x)) := by
    refine .loop st s.p s.b ((const 0).agree zero) hst ?_
    have e' := addK (a := fun z : Steps r => ∑ i ∈ Finset.range z.2.val, q z.1 i)
      (b := fun z => u z.1 z.2) (degOk.up r st) (state hst) (p.inLoop st)
    exact e'.agree fun z => by simp [st,Finset.sum_range_succ,q,z.2.isLt]
  exact e.agree fun x => by rw [Finset.sum_fin_eq_sum_range]

end Program

theorem Small.degree (s : Small n v (fun x => q (j x))) :
    Small n v (fun x => deg (j x)) := (Small.const 2).mul s

theorem Small.qLevel (s : Small n v f) : Small n v (fun x => q (level (f x))) :=
  s.roundUp (by decide)

end PolylogExtractors

end

/-! ## Binary field multiplication and powering in the register model -/

section

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

open Tower

variable {j : X → ℕ} {a b : (x : X) → K (j x)}

namespace Program

theorem fieldBit (p : Program n v (fun x => encoded (a x)))
    {i : (x : X) → Fin (deg (j x))} (u : Small n v (fun x => (i x).val)) :
    Program n v (fun x => (Tower.bits _ (a x) (i x)).val) :=
  bit (a := fun x => Tower.bits _ (a x)) p (i := i) u

theorem rootBit (s : Small n v (fun x => q (j x))) (d : Program n v f)
    {i : (x : X) → Fin (deg (j x))} (u : Small n v (fun x => (i x).val)) :
    Program n v (fun x => (Tower.bits _ (alpha (j x) ^ f x) (i x)).val) := by
  let r := d.mod ((Program.const 3).mul s.p)
  refine (r.chooseLT s.degree.p (r.unit u.p)
    (((r.sub s.degree.p).unit u.p).bitPlus ((r.sub s.p).unit u.p))).agree ?_
  intro x
  rw [power_bit]
  split <;> rfl

theorem rootPow (s : Small n v (fun x => q (j x))) (d : Program n v f) :
    Program n v (fun x => encoded (alpha (j x) ^ f x)) := by
  unfold encoded
  apply bits s.degree
  let r := fun x => deg (j x)
  exact rootBit (j := fun z : Steps r => j z.1) (s.ix r) (d.ix r)
    (i := fun z => z.2) s.degree.index

theorem compact (s : Small n v (fun x => q (j x))) :
    Program n v (fun x => encoded (1 : K (j x))) := by
  simpa only [pow_zero] using rootPow s (Program.const 0)

private theorem coeff (s : Small n v (fun x => q (j x)))
    (a₁ : Program n v (fun x => encoded (a x))) (b₁ : Program n v (fun x => encoded (b x)))
    {i k t : (x : X) → Fin (deg (j x))}
    (u : Small n v (fun x => (i x).val)) (w : Small n v (fun x => (k x).val))
    (z : Small n v (fun x => (t x).val)) :
    Program n v (fun x => (Tower.bits _ (a x) (i x) * (Tower.bits _ (b x) (k x) *
      Tower.bits _ (alpha (j x) ^ ((i x).val+(k x).val)) (t x))).val) :=
  (a₁.fieldBit u).bitTimes ((b₁.fieldBit w).bitTimes (rootBit s (u.p.add w.p) z))

private theorem rowK (s : Small n v (fun x => q (j x)))
    (a₁ : Program n v (fun x => encoded (a x))) (b₁ : Program n v (fun x => encoded (b x)))
    {i t : (x : X) → Fin (deg (j x))}
    (u : Small n v (fun x => (i x).val)) (z : Small n v (fun x => (t x).val)) :
    Program n v (fun x => (∑ k : Fin (deg (j x)), Tower.bits _ (a x) (i x) *
      (Tower.bits _ (b x) k * Tower.bits _ (alpha (j x) ^ ((i x).val+k.val)) (t x))).val) := by
  apply bitSum s.degree
  let r := fun x => deg (j x)
  exact coeff (j := fun z : Steps r => j z.1) (s.ix r) (a₁.ix r) (b₁.ix r)
    (i := fun z => i z.1) (k := fun z => z.2) (t := fun z => t z.1)
    (u.ix _) s.degree.index (z.ix _)

private theorem mulBit (s : Small n v (fun x => q (j x)))
    (a₁ : Program n v (fun x => encoded (a x))) (b₁ : Program n v (fun x => encoded (b x)))
    {t : (x : X) → Fin (deg (j x))} (z : Small n v (fun x => (t x).val)) :
    Program n v (fun x => (Tower.bits _ (a x * b x) (t x)).val) := by
  simp_rw [product_bit]
  apply bitSum s.degree
  let r := fun x => deg (j x)
  exact rowK (j := fun z : Steps r => j z.1) (s.ix r) (a₁.ix r) (b₁.ix r)
    (i := fun z => z.2) (t := fun z => t z.1) s.degree.index (z.ix _)

theorem mulK (s : Small n v (fun x => q (j x)))
    (a₁ : Program n v (fun x => encoded (a x))) (b₁ : Program n v (fun x => encoded (b x))) :
    Program n v (fun x => encoded (a x * b x)) := by
  unfold encoded
  apply bits s.degree
  let r := fun x => deg (j x)
  exact mulBit (j := fun z : Steps r => j z.1) (s.ix r) (a₁.ix r) (b₁.ix r)
    (t := fun z => z.2) s.degree.index

theorem powK (s : Small n v (fun x => q (j x)))
    (a₁ : Program n v (fun x => encoded (a x))) (b₁ : Small n v r) :
    Program n v (fun x => encoded (a x ^ r x)) := by
  let st := fun x i => encoded (a x ^ i)
  have hs : Space n r st := .width s.degree.b fun _ _ _ => repr_bound _
  refine loop st b₁.p b₁.b ((compact s).agree fun _ => by simp [st]) hs ?_
  have e := mulK (a := fun z : Steps r => a z.1 ^ z.2.val) (b := fun z => a z.1)
    (s.up r st) (state hs) (a₁.up r st)
  exact e.agree fun z => by simp [st,pow_succ]

end Program

end PolylogExtractors

end
