module

public import RFT41C14SignedRows
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

/- All inequalities concern the signed, original q entries. -/
noncomputable section
namespace RF.T41.Fourteen.Rows
open RF.T41.Cyclic
open scoped Classical

/-- All representatives in the mask agree modulo the specified integer. -/
@[expose] def OneResidue (p : ℕ) (U : Side) : Prop :=
  ∀ i ∈ U, ∀ k ∈ U, i.val % p = k.val % p

/-- Width zero and one have no loss; width two can only lose one. -/
theorem rank_pos {q : ℂ} (hq : IsPrimitiveRoot q 14) (U V : Side)
    (hu : 0 < U.card) (hv : 0 < V.card) : 1 ≤ actual q (U,V) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hu
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hv
  let a : Unit → ↥U := fun _ => ⟨i,hi⟩
  let b : Unit → ↥V := fun _ => ⟨j,hj⟩
  let M := physical q U V
  have nz : (M.submatrix a b).det ≠ 0 := by
    rw [Matrix.det_unique]
    change q^(i.val*j.val) ≠ 0
    exact pow_ne_zero _ (hq.ne_zero (by decide))
  have h := Matrix.rank_submatrix_le M a b
  rw [Matrix.rank_of_det_ne_zero nz,Fintype.card_unit] at h
  exact h

private theorem cross_mod {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (i k j l : ℕ) :
    (i*j+k*l)%p = (i*l+k*j)%p ↔ i%p = k%p ∨ j%p = l%p := by
  have val (x : ZMod p) : (x.val : ZMod p) = x := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (ZMod.val_lt x)]
  have prod (x y : ZMod p) : x*y = 0 ↔ x=0 ∨ y=0 := by
    calc
      _ ↔ ((x.val*y.val : ℕ) : ZMod p) = 0 := by rw [Nat.cast_mul,val,val]
      _ ↔ p ∣ x.val ∨ p ∣ y.val := by rw [ZMod.natCast_eq_zero_iff,hp.dvd_mul]
      _ ↔ _ := by rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,val,val]
  rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff',
    ← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [← sub_eq_zero, show (i : ZMod p)*(j : ZMod p)+(k : ZMod p)*(l : ZMod p)-
      ((i : ZMod p)*(l : ZMod p)+(k : ZMod p)*(j : ZMod p)) =
      ((i : ZMod p)-(k : ZMod p))*((j : ZMod p)-(l : ZMod p)) by ring, prod,sub_eq_zero,sub_eq_zero]

/-- Exact criterion on four labels, also valid for a repeated index. -/
theorem ratio_test {q : ℂ} (hq : IsPrimitiveRoot q 14)
    (i k j l : Label) :
    q^(i.val*j.val) * q^(k.val*l.val) = q^(i.val*l.val) * q^(k.val*j.val) ↔
    (i.val % 2 = k.val % 2 ∨ j.val % 2 = l.val % 2) ∧
    (i.val % 7 = k.val % 7 ∨ j.val % 7 = l.val % 7) := by
  have red (n : ℕ) : q^(n%14) = q^n := by
    calc
      _ = q^(n%14)*(q^14)^(n/14) := by rw [hq.pow_eq_one,one_pow,mul_one]
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  have roots (a b : ℕ) : q^a = q^b ↔ a%14=b%14 := by
    rw [← red a,← red b]
    exact ⟨hq.pow_inj (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide)),
      congrArg (fun n : ℕ => q^n)⟩
  have crt (a b : ℕ) : a%14=b%14 ↔ a%2=b%2 ∧ a%7=b%7 := by omega
  rw [← pow_add,← pow_add,roots,crt,cross_mod (by decide : Nat.Prime 2),
    cross_mod (by decide : Nat.Prime 7)]

private theorem small_rank {U V : Side} {q : ℂ} (hq : IsPrimitiveRoot q 14)
    (hu : 0 < U.card) (hv : 0 < V.card) :
    actual q (U,V) < 2 ↔
      ∀ i ∈ U, ∀ k ∈ U, ∀ j ∈ V, ∀ l ∈ V,
        q^(i.val*j.val) * q^(k.val*l.val) = q^(i.val*l.val) * q^(k.val*j.val) := by
  let M := physical q U V
  constructor
  · intro h i hi k hk j hj l hl
    by_contra bad
    let a : Fin 2 → ↥U := fun x => if x = 0 then ⟨i,hi⟩ else ⟨k,hk⟩
    let b : Fin 2 → ↥V := fun x => if x = 0 then ⟨j,hj⟩ else ⟨l,hl⟩
    have nz : (M.submatrix a b).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      exact sub_ne_zero.mpr bad
    have h' := Matrix.rank_submatrix_le M a b
    rw [Matrix.rank_of_det_ne_zero nz,Fintype.card_fin] at h'
    exact (not_le_of_gt h) h'
  · intro all
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hu
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hv
    let x0 : ↥U := ⟨x,hx⟩
    let y0 : ↥V := ⟨y,hy⟩
    have nz : M x0 y0 ≠ 0 := pow_ne_zero _ (hq.ne_zero (by decide))
    let A : Matrix ↥U Unit ℂ := Matrix.of fun i _ => M i y0
    let B : Matrix Unit ↥V ℂ := Matrix.of fun _ j => M x0 j / M x0 y0
    have fac : M = A * B := by
      ext i j
      rw [Matrix.mul_apply,Fintype.sum_unique]
      change M i j = M i y0 * (M x0 j / M x0 y0)
      rw [← mul_div_assoc,eq_div_iff nz]
      exact all i.val i.property x hx j.val j.property y hy
    change M.rank < 2
    rw [fac]
    have ht : A.rank ≤ 1 := by simpa using Matrix.rank_le_card_width A
    exact lt_of_le_of_lt ((Matrix.rank_mul_le_left _ _).trans ht) (by decide)

theorem incompatible {U : Side} (hu : 2 ≤ U.card) :
    ¬(OneResidue 2 U ∧ OneResidue 7 U) := by
  rintro ⟨h2,h7⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  have sub : U ⊆ {x} := by
    intro y hy
    apply Finset.mem_singleton.mpr
    apply ZMod.val_injective
    have p := h2 y hy x hx
    have k := h7 y hy x hx
    have a := ZMod.val_lt y
    have b := ZMod.val_lt x
    omega
  have h := Finset.card_le_card sub
  rw [Finset.card_singleton] at h
  omega

private theorem same_side (p : ℕ) (U V : Side)
    (all : ∀ i ∈ U, ∀ k ∈ U, ∀ j ∈ V, ∀ l ∈ V,
      i.val%p=k.val%p ∨ j.val%p=l.val%p) :
    OneResidue p U ∨ OneResidue p V := by
  by_cases h : OneResidue p U
  · exact Or.inl h
  · right
    intro j hj l hl
    by_contra ne
    exact h (fun i hi k hk => (all i hi k hk j hj l hl).resolve_right ne)

/-- A rank-one rectangle with both widths at least two is exactly one
of the two opposite-parity CRT rectangles. They cannot coincide. -/
theorem rank_one_iff {U V : Side} {q : ℂ} (hq : IsPrimitiveRoot q 14)
    (hu : 2 ≤ U.card) (hv : 2 ≤ V.card) :
    actual q (U,V) < 2 ↔
      (OneResidue 7 U ∧ OneResidue 2 V) ∨ (OneResidue 2 U ∧ OneResidue 7 V) := by
  rw [small_rank hq (by omega : 0 < U.card) (by omega : 0 < V.card)]
  constructor
  · intro h
    have h2 := same_side 2 U V (fun i hi k hk j hj l hl =>
      ((ratio_test hq i k j l).mp (h i hi k hk j hj l hl)).1)
    have h7 := same_side 7 U V (fun i hi k hk j hj l hl =>
      ((ratio_test hq i k j l).mp (h i hi k hk j hj l hl)).2)
    have a := incompatible hu
    have b := incompatible hv
    tauto
  · intro h i hi k hk j hj l hl
    apply (ratio_test hq i k j l).mpr
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨Or.inr (b j hj l hl),Or.inl (a i hi k hk)⟩
    · exact ⟨Or.inl (a i hi k hk),Or.inr (b j hj l hl)⟩

/-- Indicator of the required size and common residue. -/
@[expose] def indicator (p n : ℕ) (U : Side) : ℤ :=
  if U.card = n ∧ OneResidue p U then 1 else 0

theorem loss_two {q : ℂ} (hq : IsPrimitiveRoot q 14) (t : ℕ) (ht : 2 ≤ t)
    (U V : Side) :
    (if U.card = 2 ∧ V.card = t then (defect (actual q) (U,V) : ℤ) else 0) =
      indicator 7 2 U * indicator 2 t V + indicator 2 2 U * indicator 7 t V := by
  by_cases hu : U.card = 2
  · by_cases hv : V.card = t
    · have ha := rank_pos hq U V (by omega) (by omega)
      have hb := rank_one_iff hq (by omega : 2 ≤ U.card) (by omega : 2 ≤ V.card)
      have hc := incompatible (by omega : 2 ≤ U.card)
      rw [ite_eq_left (And.intro hu hv)]
      change ((min U.card V.card - actual q (U,V) : ℕ) : ℤ) = _
      rw [hu,hv,min_eq_left ht]
      by_cases h : actual q (U,V) < 2
      · have he : actual q (U,V) = 1 := by omega
        rcases hb.mp h with ⟨a,b⟩|⟨a,b⟩
        · have ne : ¬ OneResidue 2 U := fun c => hc ⟨c,a⟩
          simp [he,indicator,hu,hv,a,b,ne]
        · have ne : ¬ OneResidue 7 U := fun c => hc ⟨a,c⟩
          simp [he,indicator,hu,hv,a,b,ne]
      · have hz : 2 - actual q (U,V) = 0 := by omega
        have p : ¬(OneResidue 7 U ∧ OneResidue 2 V) := fun x => h (hb.mpr (Or.inl x))
        have r : ¬(OneResidue 2 U ∧ OneResidue 7 V) := fun x => h (hb.mpr (Or.inr x))
        rw [hz]
        by_cases a : OneResidue 7 U
        · have b : ¬ OneResidue 2 V := fun c => p ⟨a,c⟩
          have c : ¬ OneResidue 2 U := fun c => hc ⟨c,a⟩
          simp [indicator,b,c]
        · by_cases b : OneResidue 2 U
          · have c : ¬ OneResidue 7 V := fun c => r ⟨b,c⟩
            simp [indicator,a,c]
          · simp [indicator,a,b]
    · simp [hv,indicator]
  · simp [hu,indicator]

end RF.T41.Fourteen.Rows
