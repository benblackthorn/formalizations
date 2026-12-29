module

public import Cyc22TwelveSingles
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

open Polynomial

theorem peel {P : K[X]} {u : K} {d : ℕ} (h : P.eval u = 0)
    (hd : P.natDegree ≤ d+1) :
    ∃ Q : K[X], P = (X - C u) * Q ∧ Q.natDegree ≤ d := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot (p := P) (a := u)).mpr h
  refine ⟨Q,hQ,?_⟩
  by_cases hz : Q = 0
  · simp [hz]
  rw [hQ, (monic_X_sub_C u).natDegree_mul' hz, natDegree_X_sub_C] at hd
  omega

theorem peel_line {B : K[X]} {u : K} (h : B.eval u = 0) (hn : B ≠ 0)
    (hd : B.natDegree < 2) : ∃ b : K, b ≠ 0 ∧ B = (X-C u) * C b := by
  obtain ⟨Q,hQ,hq⟩ := peel (d := 0) h (by omega)
  have hb := hQ.trans (congrArg (fun Y => (X-C u)*Y) (eq_C_of_natDegree_le_zero hq))
  refine ⟨Q.coeff 0,?_,hb⟩
  intro hz
  exact hn (by simpa [hz] using hb)

theorem cancellation {u b : K} (hb : b ≠ 0) {A B Q : K[X]}
    (ha : A = (X-C u) * Q) (hh : B = (X-C u) * C b)
    {x y : K} (hx : x ≠ u) (h : A.eval x = -y * B.eval x) :
    (-(C b⁻¹ * Q)).eval x = y := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have he : Q.eval x = -y*b := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    calc
      _ = A.eval x := by simp [ha]
      _ = -y * B.eval x := h
      _ = _ := by rw [hh,eval_mul,eval_sub,eval_X,eval_C,eval_C]; ring
  rw [eval_neg, eval_mul, eval_C, he]
  field_simp

namespace ColumnFrame
variable {V : Shore} (c : ColumnFrame V)

theorem interpolate (hf : SixField.Fault 7 2 (keys V 0) (keys V 1)) :
    ∃ H : K[X], H.natDegree ≤ 5 ∧ ∀ x ∈ c.singles, H.eval x = keySign V x := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨A,B,ha,hb,hn,hp,hm⟩ := hf
  have da : A.natDegree ≤ 5+1 := by
    rcases ha with h | h
    · simp [h]
    · omega
  have db : B.natDegree < 2 := Or.resolve_left hb hn
  have heu := sub_eq_zero.mp (hm c.u c.double_mem.2)
  have hbu : B.eval c.u = 0 := by
    have h := hp c.u c.double_mem.1
    rw [heu,← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by decide)
  obtain ⟨Q,hQ,hq⟩ := peel (d := 5) (heu.trans hbu) da
  obtain ⟨b,hbn,hB⟩ := peel_line hbu hn db
  refine ⟨-(C b⁻¹ * Q),?_,?_⟩
  · rw [natDegree_neg]
    exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hq)
  · intro x hx
    obtain ⟨xu,hx'⟩ := Finset.mem_erase.mp hx
    apply cancellation hbn hQ hB xu
    by_cases he : x ∈ keys V 0
    · rw [keySign, ite_eq_left he, neg_one_mul]
      exact eq_neg_iff_add_eq_zero.mpr (hp x he)
    · rw [keySign, ite_eq_right he, neg_neg, one_mul]
      exact sub_eq_zero.mp (hm x ((Finset.mem_union.mp hx').resolve_left he))

end ColumnFrame

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
