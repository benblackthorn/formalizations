module

public import ConductorDescent.Interval.EchoBatch
import ConductorDescent.Interval.EchoRotate

/-!
# Soundness of the paired-sum calculation

The cases of zero coefficient and zero sum use the
corresponding equations directly. All nonzero divisions
use the verified inverse law.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

variable {a b : K} {x r s u v : Data} {l : Lists}

private theorem marked (h : Laws a b x r s u v)
    (ha : present (index l.a) a = true) (hb : present (index l.b) b = true) :
    mismatch l x.1 (bar (a-b)) r.1 s.1 u.1 v.1 (tr b) = false := by
  simp only [mismatch, mark h.marks, involution, sub_sub_cancel, ha, hb, Bool.not_true,
    Bool.false_or, h.equal, ne_eq, not_true_eq_false, decide_false]

private theorem traced (h : Laws a b x r s u v) (ne : x.1 ≠ 0)
    (ha : present (index l.a) a = true) (hb : present (index l.b) b = true)
    (mem : tr b ∈ traces l.b)
    (bad : checkTrace l (r.1+s.1) x r s u v = true) : False := by
  have m : (x.2 - (r.1-s.1) * bar x.1) * x.1⁻¹ = bar (a-b) := by
    apply cancel_right _ ne
    rw [h.first, add_sub_cancel_right]
  have eq : cost r s u v - r.1 * bar (a-b) - reflect u.1 * (a-b) = (r.1+s.1) * tr b := by
    rw [h.second]
    ring
  simp only [checkTrace, m, involution, eq] at bad
  split at bad
  next e =>
    simp only [e, zero_mul, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at bad
    have impossible := List.all_eq_true.mp bad _ mem
    rw [marked h ha hb] at impossible
    contradiction
  next e =>
    rw [cancel_right rfl e, marked h ha hb] at bad
    contradiction

private theorem coupled (h : Laws a b x r s u v) (nz : present (index l.x) 0 = false)
    (ha : present (index l.a) a = true) (hb : present (index l.b) b = true)
    (mem : tr b ∈ traces l.b) (hx : Includes (index l.x) x)
    (bad : checkPair l (r.1+s.1) r s u v = true) : False := by
  have ne : x.1 ≠ 0 := by
    intro e
    have yes := hx.1
    rw [e,nz] at yes
    contradiction
  unfold checkPair at bad
  dsimp only at bad
  split at bad
  next e =>
    have eq := h.third
    rw [e,mul_zero,zero_add] at eq
    exact of_decide_eq_true bad eq
  next e =>
    have solve : -(u.1 * bar r.1 + v.1 * bar s.1) * (reflect (u.1-v.1))⁻¹ = x.1 := by
      apply cancel_right _ e
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_left h.third
    simp only [solve,hx.1,hx.2,Prod.mk.eta,Bool.not_true,Bool.false_or] at bad
    exact traced h ne ha hb mem bad

private theorem chosen (h : Laws a b x r s u v)
    (nz : present (index l.x) 0 = false)
    (ha : present (index l.a) a = true) (hb : present (index l.b) b = true)
    (mem : tr b ∈ traces l.b) (hx : Includes (index l.x) x)
    (hr : Includes (index l.r) r) (hs : Includes (index l.s) s)
    (hu : Includes (index l.u) u) (hv : Includes (index l.v) v)
    (thin : r.1 + s.1 = 0 → small r.1 = true)
    (bad : excluded l (r.1+s.1) = true) : False := by
  have left := match_mem (thin := decide (r.1+s.1 = 0)) hr hs rfl
    (fun eq => thin (of_decide_eq_true eq))
  have right := match_mem (thin := false) hu hv h.linear
    (fun eq => False.elim (Bool.false_ne_true eq))
  exact coupled h nz ha hb mem hx
    (List.all_eq_true.mp (List.all_eq_true.mp bad _ left) _ right)

theorem inconsistent {e f : Data} (h : Laws e.1 f.1 x r s u v)
    (he : e ∈ l.a) (hf : f ∈ l.b) (hx : x ∈ l.x) (hr : r ∈ l.r) (hs : s ∈ l.s)
    (hu : u ∈ l.u) (hv : v ∈ l.v)
    (valid : ready l = true) (all : totals.all (excluded l) = true) : False := by
  simp only [ready, Bool.and_eq_true, Bool.not_eq_true'] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨ca,cb⟩,cx⟩,cr⟩,cs⟩,cu⟩,cv⟩,nz⟩ := valid
  obtain ⟨i,mem,thin⟩ := normalize r.1 s.1
  exact chosen (rotate h i) nz (check ca he).1 (check cb hf).1
    (trace_mem hf) (covered cx hx i) (covered cr hr (i+i)) (covered cs hs (i+i))
    (covered cu hu (-(i+i))) (covered cv hv (-(i+i))) thin (List.all_eq_true.mp all _ mem)

end ConductorDescent.Interval.Echo
