module

public import Order25OrbitAffinePhysical
public import Order25OrbitAffineCharacter
import Order25OrbitAffineExtract
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- For d ≠ 0, shifting x by d³ gives character cancellation. Use it to verify both Gram
identities for the coefficient arrays. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
open TransposeJoin

variable {K : Type*} [CommRing K] (w : Fifth K)

theorem rows_read {A B : Table} {m : Move} (edge : Reads m A B)
    (p : Rows w A) : Rows w B := by
  intro i j ne
  let term (k : Site) := w.χ (A (m.rows i) k) * w.c (w.χ (A (m.rows j) k))
  have zero : (∑ k : Site, term (m.cols k)) = 0 :=
    (Equiv.sum_comp m.cols term).trans (p (m.rows i) (m.rows j) (fun e => ne (m.rows.injective e)))
  calc
    _ = ∑ k : Site, term (m.cols k)*w.χ (m.f i-m.f j) := by
      apply Finset.sum_congr rfl
      intro k _
      unfold term
      rw [character_sub,character_sub,← w.add]
      apply congrArg w.χ
      rw [edge i k,edge j k]
      ring
    _ = 0 := by rw [← Finset.sum_mul,zero,zero_mul]

theorem bh_move {A B : Table} (edge : Ordinary A B) (p : BH w A) : BH w B := by
  obtain ⟨m,e⟩ := edge
  exact ⟨rows_read w e p.1,rows_read w (flipped e) p.2⟩

private def bump (d : Five) : Equiv.Perm Five where
  toFun x := x+d
  invFun x := x-d
  left_inv x := add_sub_cancel_right x d
  right_inv x := sub_add_cancel x d

variable [IsDomain K]

theorem osc (d : Five) (hd : d≠0) : (∑ x : Five, w.χ (d*x)) = 0 := by
  have shift : (∑ x : Five, w.χ (d*x))*w.χ 1 = ∑ x : Five, w.χ (d*x) := by
    calc
      _ = ∑ x : Five, w.χ (d*(x+d^3)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_add,inv5 d hd,w.add]
      _ = _ := Equiv.sum_comp (bump (d^3)) (fun x => w.χ (d*x))
  have z : (∑ x : Five, w.χ (d*x)) * (w.χ 1-1) = 0 := by
    rw [mul_sub,shift,mul_one,sub_self]
  exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr w.nontrivial)

theorem array_rows (b : Grid) : Rows w (array b) := by
  intro i j ne
  have entry (k x : Five) :
      w.χ (array b i (k,x)) * w.c (w.χ (array b j (k,x))) =
        w.χ ((i.2-j.2)*k + (face b i.1 k-face b j.1 k)) * w.χ ((i.1-j.1)*x) := by
    rw [character_sub,← w.add]
    apply congrArg w.χ
    unfold array
    ring
  rw [Fintype.sum_prod_type]
  simp only [entry,← Finset.mul_sum]
  by_cases h : i.1=j.1
  · have nz : i.2≠j.2 := fun e => ne (Prod.ext h e)
    simp only [h,sub_self,add_zero,zero_mul,w.at_zero]
    rw [← Finset.sum_mul,osc w _ (sub_ne_zero.mpr nz),zero_mul]
  · apply Finset.sum_eq_zero
    intro k _
    rw [osc w _ (sub_ne_zero.mpr h),mul_zero]

theorem array_bh (b : Grid) : BH w (array b) := by
  refine ⟨array_rows w b,?_⟩
  rw [transposed]
  exact array_rows w (tr b)

variable [CharZero K]

theorem covered_iff (A : Table) :
    Covered (tag A) ↔ BH w A ∧ HasTranslation A ∧ HasColumn A := by
  constructor
  · intro h
    obtain ⟨b,e⟩ := (covered_at A).mp h
    exact ⟨bh_move w e (array_bh w b),live_of_covered A h⟩
  · rintro ⟨p,r,c⟩
    exact both_covered A (full_of_bh w p) r c

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
