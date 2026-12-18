module

public import ConductorDescent.Interval.Upper.LagCounts
import ConductorDescent.Further.Range.IntegralGap
import ConductorDescent.SmallNorm.PowerPartition

/-!
# Eliminating a positive mixed row at order thirty-eight
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

namespace Triple

private theorem elevated (qp : q.Prime) (qd : q ∣ k) {a : ℂ} (ha : a ∈ roots k)
    (choice : q = 11 ∨ q = 13) :
    ((cycleBag q a).map (· ^ 11)).sum = if q = 11 then (11 : ℂ) * a ^ 11 else 0 := by
  rcases choice with rfl | rfl
  · rw [SmallNorm.cycle_repeat qp (dvd_refl _), Multiset.sum_replicate,
      nsmul_eq_mul, ite_eq_left rfl, Nat.cast_ofNat]
  have one : Uniform k 13 (cycleBag 13 a) := by
    simpa only [add_zero] using (LengthCycles.cons (P := (· = 13)) 13 a qp qd ha rfl .nil)
  rw [ite_eq_right (by decide : (13 : ℕ) ≠ 11)]
  exact one.powered (fun _ _ _ h => h.symm ▸ (by decide : Nat.Coprime 11 13))

theorem widths (two : w.TwoPrimes) :
    (w.q = 11 ∨ w.q = 13) ∧ (w.r = 11 ∨ w.r = 13) ∧ (w.s = 11 ∨ w.s = 13) :=
  ⟨two 0, two 1, two 2⟩

theorem high_sum (n : Fintype.card G = 38) (two : w.TwoPrimes)
    (mixed : ¬ (w.q = w.r ∧ w.r = w.s)) :
    ∃ a ∈ roots k, rowSum (fun x => A x ^ 11) = 1 + (11 : ℂ) * a ^ 11 := by
  obtain ⟨l, m, r⟩ := widths two
  have := w.length
  rcases w.layout with ⟨e, _⟩ | ⟨_, _, first, eq⟩
  · omega
  have power : rowSum (fun x => A x ^ 11) = ((rowBag A).map (· ^ 11)).sum := by
    rw [rowBag, Multiset.map_map]
    rfl
  rw [power, eq, first]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton,
    one_pow, elevated w.qp w.qd w.ha l, elevated w.rp w.rd w.hc m, elevated w.sp w.sd w.hd r]
  by_cases h : w.q = 11
  · exact ⟨_, w.ha, by simp [h, show w.r = 13 by omega, show w.s = 13 by omega]⟩
  by_cases e : w.r = 11
  · exact ⟨_, w.hc, by simp [h, e, show w.s = 13 by omega]⟩
  exact ⟨_, w.hd, by simp [h, e, show w.s = 11 by omega]⟩

end Triple

theorem no_thirty_eight [Group G] (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 38) (mixed : ¬ (w.q = w.r ∧ w.r = w.s)) (v : Triple k B) : False := by
  have c : Counts k 6 A B := by
    have h := counts b pair (.inr (.inr n)) mixed v
    rwa [n] at h
  obtain ⟨a, ha, eq⟩ := Triple.high_sum n (w.two_primes b pair (.inr (.inr n))) mixed
  have mem {U : G → ℂ} (row : IsRow k U) :
      rowSum (fun x => U x ^ 11) ∈ AddSubgroup.closure (roots k) :=
    AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.subset_closure (letter_pow (row i)))
  have h := powered_identity b.odd.pos pair.1 pair.2.1 (by decide : Nat.Coprime 11 13) c.six
  exact integral_gap b.odd.pos (by decide : 3 ≤ (11 : ℕ)) (mem pair.2.1) (mem pair.1)
    (AddSubgroup.subset_closure (letter_pow (j := 11) ha))
    (pow_ne_zero 11 (letter_ne_zero b.hk.ne_zero ha)) (by simpa using eq) ((add_comm _ _).trans h)

end ConductorDescent.Interval.Upper
