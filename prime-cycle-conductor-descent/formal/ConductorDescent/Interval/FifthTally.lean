module

public import ConductorDescent.Interval.FifthBase

/-!
# All ordered pairs in a positive row

An ordered edge of the triangle has twenty-five ordered pairs
above it. A directed edge to or from the singleton has five.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k m : ℕ} {G : Type u} [Fintype G] [Group G] {A : G → ℂ}
  {L : Layout k A} {z : ℂ}

omit [Group G] in
theorem Layout.Pentagons.single (l : L.Pentagons) : L.s = 1 := by
  have a := L.shape
  have : L.q = 5 := l 2
  have : L.p = 5 := l 0
  unfold Shape at a
  omega

omit [Group G] in
theorem Layout.Pentagons.sum (l : L.Pentagons) (dm : 5 ∣ m) (f : ℂ → ℕ) :
    ∑ x, f (A x ^ m) = f 1 + 5 * ∑ i, f (L.label i ^ m) := by
  let W (i) := univ.filter fun x => L.site x = i
  have first : ∑ x ∈ W none, f (A x ^ m) = f 1 := by
    have eq (x) (hx : x ∈ W none) : f (A x ^ m) = f 1 := by
      rw [L.mark x (mem_filter.mp hx).2,one_pow]
    rw [sum_congr rfl eq,sum_const,show (W none).card = L.s from L.single,l.single,one_smul]
  have block (i) : ∑ x ∈ W (some i), f (A x ^ m) = 5 * f (L.label i ^ m) := by
    have eq (x) (hx : x ∈ W (some i)) : f (A x ^ m) = f (L.label i ^ m) := by
      have e := L.fixed i x (mem_filter.mp hx).2
      rw [l i] at e
      obtain ⟨a,rfl⟩ := dm
      rw [pow_mul,pow_mul,e]
    have size : (W (some i)).card = 5 := by
      have a := L.broad i
      have b : (L.block i).card ≤ sizes L.p L.q i := L.width i
      rw [l i,l.single] at a
      rw [l i] at b
      change (L.block i).card = 5
      omega
    rw [sum_congr rfl eq,sum_const,size,smul_eq_mul]
  rw [← sum_fiberwise univ L.site (fun x => f (A x ^ m)),Fintype.sum_option,first]
  exact congrArg (f 1 + ·) ((sum_congr rfl (fun i _ => block i)).trans (mul_sum ..).symm)

/-- Block labels at a specified power. -/
@[expose]
noncomputable def Layout.vertices (L : Layout k A) (m : ℕ) (h : ℂ) : Finset (Fin 3) :=
  univ.filter fun i => L.label i ^ m = h

/-- Directed singleton edges. -/
@[expose]
noncomputable def Layout.ends (L : Layout k A) (m : ℕ) (h : ℂ) : ℕ :=
  (L.vertices m h).card + (L.vertices m h⁻¹).card

/-- Total multiplicity over all lags at a nonidentity label. -/
@[expose]
noncomputable def Layout.tally (L : Layout k A) (m : ℕ) (h : ℂ) : ℕ :=
  25 * (L.sides m h).card + 5 * L.ends m h

omit [Group G] in
theorem Layout.side_sum (hk : 0 < k) (ne : z ≠ 1) :
    (L.sides m z).card = ∑ i, ∑ j, if L.label i ^ m / L.label j ^ m = z then 1 else 0 := by
  have e : L.sides m z = directions m L.label z := by
    apply filter_eq_self.mpr
    rintro ⟨i,j⟩ h e
    change i = j at e
    subst j
    exact ne ((mem_filter.mp h).2.symm.trans (div_self (pow_ne_zero _ (L.nz hk _))))
  rw [e,directions,card_filter,sum_product]

theorem Layout.all_pairs (hk : 0 < k) (l : L.Pentagons) (dm : 5 ∣ m) (ne : z ≠ 1) :
    ∑ t, powerCount m z (products t A) = L.tally m z := by
  let F := fun x y : ℂ => if x/y = z then 1 else 0
  have each (x : G) :
      (∑ t, if (A x * star (A (x*t))) ^ m = z then 1 else 0) =
        ∑ y, F (A x ^ m) (A y ^ m) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft x) (fun y => F (A x ^ m) (A y ^ m))]
    refine sum_congr rfl fun t _ => ?_
    rw [star_eq_inv hk.ne' (L.row _),← div_eq_mul_inv,div_pow]
    rfl
  have line (a : ℂ) := l.sum dm (F a)
  have expand := l.sum dm (fun a => ∑ y, F a (A y ^ m))
  simp only [products,powerCount_row]
  rw [sum_comm]
  simp_rw [each]
  rw [expand]
  simp_rw [line]
  rw [sum_add_distrib,← mul_sum]
  simp only [Layout.tally,Layout.ends,Layout.vertices,card_filter,Layout.side_sum hk ne,
    F,div_one,one_div,inv_eq_iff_eq_inv,Ne.symm ne,ite_false]
  omega

end ConductorDescent.Interval.SignedEven
