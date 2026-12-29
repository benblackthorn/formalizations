module

public import Cyc22TinyTwoSigns

public section

namespace Cyc22Tiny11.TwoHits
open scoped BigOperators Classical

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private def first (u : F) : F :=
  if u=3 ∨ u=6 ∨ u=10 then 4 else if u=2 ∨ u=4 ∨ u=7 then 5 else 7

private def second (u : F) : F := if u=10 then 7 else 8

/-- Normalize b,c to 0,1; this is an eleven-by-eleven scalar test.
    The two listed cells may over-cover the possible holes. -/
private theorem cells : ∀ u t : F, u ≠ 0 → u ≠ 1 →
    (u-t)^5 = (-t)^5 → (1-t)^5 = (-t)^5 →
    t = first u ∨ t = second u := by decide

/-- Equality of fifth powers of the three displacements from the reference key. -/
@[expose] def Signs (a b c l : F) : Prop :=
  (a-l)^5 = (b-l)^5 ∧ (c-l)^5 = (b-l)^5

theorem at_most_two {a b c : F} (ab : a ≠ b) (ac : a ≠ c) (cb : c ≠ b) :
    ∃ i j : F, ∀ l, Signs a b c l → l=i ∨ l=j := by
  let d := c-b
  let norm (x : F) := (x-b)*d⁻¹
  have nz : d ≠ 0 := sub_ne_zero.mpr cb
  have undo (x : F) : norm x*d+b = x := by
    unfold norm
    rw [mul_assoc,inv_mul_cancel₀ nz,mul_one,sub_add_cancel]
  have u0 : norm a ≠ 0 := by
    intro h
    exact ab ((undo a).symm.trans (by rw [h,zero_mul,zero_add]))
  have u1 : norm a ≠ 1 := by
    intro h
    apply ac
    calc
      _ = norm a*d+b := (undo a).symm
      _ = c := by rw [h,one_mul]; exact sub_add_cancel c b
  refine ⟨first (norm a)*d+b,second (norm a)*d+b,?_⟩
  intro l h
  have lift (x : F) (hx : (x-l)^5 = (b-l)^5) :
      (norm x - norm l)^5 = (-(norm l))^5 := by
    have ex : norm x - norm l = (x-l)*d⁻¹ := by unfold norm; ring
    have el : -(norm l) = (b-l)*d⁻¹ := by unfold norm; ring
    rw [ex,el,mul_pow,mul_pow,hx]
  have plus := lift c h.2
  have top : norm c = 1 := mul_inv_cancel₀ nz
  rw [top] at plus
  rcases cells (norm a) (norm l) u0 u1 (lift a h.1) plus with one | two
  · exact Or.inl ((undo l).symm.trans (by rw [one]))
  · exact Or.inr ((undo l).symm.trans (by rw [two]))

theorem three_impossible {a b c i j k : F} (ab : a ≠ b) (ac : a ≠ c)
    (cb : c ≠ b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : Signs a b c i) (hj : Signs a b c j) (hk : Signs a b c k) : False := by
  obtain ⟨r,s,cover⟩ := at_most_two ab ac cb
  rcases cover i hi with ir | is' <;> rcases cover j hj with jr | js <;>
    rcases cover k hk with kr | ks
  · exact ij (ir.trans jr.symm)
  · exact ij (ir.trans jr.symm)
  · exact ik (ir.trans kr.symm)
  · exact jk (js.trans ks.symm)
  · exact jk (jr.trans kr.symm)
  · exact ik (is'.trans ks.symm)
  · exact ij (is'.trans js.symm)
  · exact ij (is'.trans js.symm)

end Cyc22Tiny11.TwoHits
