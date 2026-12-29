module

public import RFC2pNewtonBlocks
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.C2pNewton

variable {p t : ℕ} {R : Type*} [CommRing R]

/-- These are physical labels modulo 2p. There is no change of frequency. -/
@[expose] def labelled (q : R) (U V : Finset (Fin (2*p))) : Matrix (↥U) (↥V) R :=
  fun i j => q ^ (i.val.val * j.val.val)

private theorem reduce_powers {w : R} (hw : w^p = 1) (i j : ℕ) :
    (w ^ i) ^ j = (w ^ (i%p)) ^ (j%p) := by
  rw [pow_eq_pow_mod i hw]
  have he : (w ^ (i%p)) ^ p = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hw, one_pow]
  exact pow_eq_pow_mod j he

theorem site_power {w : R} (hw : w^p = 1) (i j : ℕ) :
    (-w) ^ (i*j) = (w ^ (i%p)) ^ (j%p) * ((-1 : R) ^ (i%2)) ^ (j%2) := by
  rw [show -w = w * (-1) from (mul_neg_one w).symm, pow_mul, mul_pow, mul_pow]
  exact congrArg₂ (· * ·) (reduce_powers hw i j)
    (reduce_powers (show (-1 : R)^2 = 1 by simp) i j)

theorem site_eq (ht : p = 2*t+1) {i j : Fin (2*p)}
    (hr : i.val % p = j.val % p) (he : i.val % 2 = j.val % 2) : i = j := by
  apply Fin.ext
  by_cases h : i.val < p
  · rw [Nat.mod_eq_of_lt h] at hr
    by_cases k : j.val < p
    · rwa [Nat.mod_eq_of_lt k] at hr
    · have hk : p ≤ j.val := Nat.le_of_not_gt k
      rw [Nat.mod_eq_sub_mod hk, Nat.mod_eq_of_lt (show j.val-p < p by omega)] at hr
      omega
  · have hk : p ≤ i.val := Nat.le_of_not_gt h
    rw [Nat.mod_eq_sub_mod hk, Nat.mod_eq_of_lt (show i.val-p < p by omega)] at hr
    by_cases k : j.val < p
    · rw [Nat.mod_eq_of_lt k] at hr
      omega
    · have hl : p ≤ j.val := Nat.le_of_not_gt k
      rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (show j.val-p < p by omega)] at hr
      omega

/-- An ordering of the entire original row mask, not just of a witness subset. -/
structure Split (U : Finset (Fin (2*p))) where
  /-- Size of the first block of selected labels. -/
  a : ℕ
  /-- Size of the second block of selected labels. -/
  b : ℕ
  /-- Bijection from the disjoint block indices to the selected labels. -/
  e : (Fin a ⊕ Fin b) ≃ ↥U
  even : ∀ i, (e (Sum.inl i)).val.val % 2 = 0
  odd : ∀ i, (e (Sum.inr i)).val.val % 2 = 1

/-- A split always exists. The rank theorem works with any within-block order. -/
noncomputable def splitMask (U : Finset (Fin (2*p))) : Split U := by
  let P : ↥U → Prop := fun i => i.val.val % 2 = 0
  letI : DecidablePred P := fun i => Nat.decEq (i.val.val % 2) 0
  let f := (Fintype.equivFin {i : ↥U // P i}).symm
  let g := (Fintype.equivFin {i : ↥U // ¬ P i}).symm
  refine ⟨_, _, (Equiv.sumCongr f g).trans (Equiv.sumCompl P), ?_, ?_⟩
  · intro i
    exact (f i).property
  · intro i
    change (g i).val.val.val % 2 = 1
    have h : (g i).val.val.val % 2 ≠ 0 := (g i).property
    omega

variable {U : Finset (Fin (2*p))}

theorem Split.card (S : Split U) : S.a + S.b = U.card := by
  simpa using Fintype.card_congr S.e

/-- Selected label residues modulo the prime, continued by zero. -/
@[expose] def residueList {n : ℕ} (ℓ : Fin n → ↥U) (k : ℕ) : ℕ :=
  if h : k < n then (ℓ ⟨k,h⟩).val.val % p else 0

theorem residue_injective {n : ℕ} {w : R} (hw : IsPrimitiveRoot w p)
    (ht : p = 2*t+1) (ℓ : Fin n → ↥U) (hl : Function.Injective ℓ)
    (he : ∀ i j, (ℓ i).val.val % 2 = (ℓ j).val.val % 2) :
    Function.Injective (fun i : Fin n => w ^ residueList ℓ i.val) := by
  intro i j h
  simp only [residueList, dite_eq_left i.isLt, dite_eq_left j.isLt] at h
  have hp : 0 < p := by omega
  exact hl (Subtype.ext (site_eq ht (hw.pow_inj (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) h)
    (he i j)))

/-- Prime residues of the first block. -/
@[expose] def Split.x (S : Split U) : ℕ → ℕ :=
  residueList (U := U) (n := S.a) (fun i => S.e (Sum.inl i))
/-- Prime residues of the second block. -/
@[expose] def Split.y (S : Split U) : ℕ → ℕ :=
  residueList (U := U) (n := S.b) (fun i => S.e (Sum.inr i))

theorem Split.raw_eq (S : Split U) {w : R} (hw : w^p = 1) (V : Finset (Fin (2*p))) :
    raw S.a S.b (fun j => w ^ S.x j) (fun j => w ^ S.y j)
      (fun j : ↥V => j.val.val % p) (fun j => (-1 : R) ^ (j.val.val % 2)) =
    (labelled (-w) U V).submatrix S.e (Equiv.refl ↥V) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.submatrix_apply]
  change _ = (-w)^((S.e i).val.val * j.val.val)
  rw [site_power hw]
  cases i with
  | inl i => simp [raw, Split.x, residueList, S.even]
  | inr i => simp [raw, Split.y, residueList, S.odd]

end Legendre.Kary.Signed.C2pNewton
