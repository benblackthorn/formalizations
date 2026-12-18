module

public import ConductorDescent.Interval.CrossCheck
import ConductorDescent.Interval.CrossRotate

/-!
# Soundness of the opposed-pair test

The first marked trace is among the checked values,
and the recovered second mark must occur in its table.
-/

public section

namespace ConductorDescent.Interval.Cross

universe u v

open Finset Digits Triad Moment

variable {a b : K} {x r u t v : Data}

private theorem solved (h : Laws a b x r u t v) (nz : bar x.1 ≠ 0) :
    solve x r u (tr a) = t.1 := by
  apply cancel_right _ nz
  rw [h.second, sub_sub_cancel, mul_comm]

private theorem recovered (h : Laws a b x r u t v) (nz : x.1 ≠ 0) :
    other x r t.1 v.1 (tr a) = b := by
  have eq : (x.2 - r.1 * bar x.1 - v.1 * bar t.1) * x.1⁻¹ = bar (a-b) := by
    apply cancel_right _ nz
    rw [h.first]
    ring
  rw [other, eq, other_mark h.marks]

private theorem impossible {i j k : ℕ} (h : Laws a b x r u t v) (nz : x.1 ≠ 0 ∧ bar x.1 ≠ 0)
    (hb : present i b = true) (ht : Includes j t) (hv : Includes k v)
    (bad : fails i j k x r u (tr a) = true) : False := by
  simp only [fails, solved h nz.2, ← h.right, recovered h nz.1, hb, ht.1, hv.1,
    ht.2, hv.2, Bool.not_true, Bool.false_or, decide_eq_true_eq] at bad
  exact bad h.third

private theorem mismatch {i j k l : ℕ} {ls : List K}
    (h : Laws a b x r u t v) (nz : x.1 ≠ 0 ∧ bar x.1 ≠ 0) (mem : tr a ∈ ls)
    (hb : present i b = true) (ht : Includes j t) (hv : Includes k v) (hu : Includes l u)
    (bad : (!present l (reflect r.1) ||
      ls.all (fails i j k x r (reflect r.1,lookup l (reflect r.1)))) = true) :
    False := by
  simp only [← h.left, hu.1, hu.2, Prod.mk.eta, Bool.not_true, Bool.false_or] at bad
  exact impossible h nz hb ht hv (List.all_eq_true.mp bad _ mem)

theorem inconsistent {as bs xs rs us ts vs : List Data} {e f : Data}
    (h : Laws e.1 f.1 x r u t v)
    (he : e ∈ as) (hf : f ∈ bs) (hx : x ∈ xs)
    (hr : r ∈ rs) (hu : u ∈ us) (ht : t ∈ ts) (hv : v ∈ vs)
    (bad : empty as bs xs rs us ts vs = true) : False := by
  simp only [empty, Bool.and_eq_true] at bad
  obtain ⟨⟨⟨⟨⟨cb,cr⟩,cu⟩,ct⟩,cv⟩, fail⟩ := bad
  let d := offset x
  obtain ⟨ne,m⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fail _ (representative hx))
  have pairs := List.all_eq_true.mp m _ (readout_mem (covered cr hr (d+d)))
  exact mismatch (rotate h d) (of_decide_eq_true ne) (trace_mem he)
    (check cb hf).1 (covered ct ht (d+d+d)) (covered cv hv (-(d+d+d)))
    (covered cu hu (-(d+d))) pairs

end ConductorDescent.Interval.Cross
