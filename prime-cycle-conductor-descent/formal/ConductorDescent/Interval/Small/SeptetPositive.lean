module

public import ConductorDescent.Interval.Small.SeptetUniform
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.Interval.AssemblyBags
import ConductorDescent.Applications.ProjectedEnergy

/-!
# A heptagon at each nonidentity shift forces two positive rows
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

theorem Lag.no_fifth (dv : 3 ∣ k) (h : Lag k 7 X) : (X.map (· ^ 5)).sum = 0 := by
  obtain ⟨d7, a, ha, b, hb, c, hc, d, hd, rfl⟩ := h
  simp only [show 10 - 7 = 3 by decide, Multiset.map_add, Multiset.sum_add,
    off_block (by decide) dv ha (by decide : Nat.Coprime 5 3),
    off_block (by decide) dv hb (by decide : Nat.Coprime 5 3),
    off_block (by decide) dv hc (by decide : Nat.Coprime 5 3),
    off_block (by decide) d7 hd (by decide : Nat.Coprime 5 7), zero_add]

omit [Group G] in
theorem positive_of_small (hk : 0 < k) (n : Fintype.card G = 7) (h : Row k A)
    (small : ‖rowSum (fun i => A i ^ 5)‖ ^ 2 ≤ 2) : Double k 3 3 A := by
  refine h.resolve_right fun neg => ?_
  obtain ⟨a3, _, a, ha, b, hb, eq⟩ := (neg.minus (by omega)).2
  rw [Assembly.completed] at eq
  have out := congrArg (fun V : Multiset ℂ => (V.map (· ^ 5)).sum) eq
  simp only [Multiset.map_cons, Multiset.sum_cons, one_pow, Multiset.map_add, Multiset.sum_add,
    off_block (by decide) a3 ha (by decide : Nat.Coprime 5 3),
    SmallNorm.collapse (by decide : Nat.Prime 5), row_power, zero_add] at out
  have bound := norm_add_le (1 : ℂ) (rowSum (fun i => A i ^ 5))
  rw [out, norm_mul, Complex.norm_natCast, norm_pow,
    Complex.norm_eq_one_of_pow_eq_one hb hk.ne', one_pow, mul_one, norm_one] at bound
  norm_num at bound
  nlinarith

theorem positive (hk : 0 < k) (dv : 3 ∣ k) (n : Fintype.card G = 7)
    (pair : (A, B) ∈ legendrePairs k G) (l : Row k A) (r : Row k B)
    (h : Pattern k 7 A B) : Double k 3 3 A ∧ Double k 3 3 B := by
  have bound := projected_energy (b := 0) hk pair.1 pair.2.1 5 (fun t ne => by
    rw [(h t ne).no_fifth dv, norm_zero])
  rw [mul_zero, add_zero] at bound
  exact ⟨positive_of_small hk n l (by linarith [sq_nonneg ‖rowSum (fun i => B i ^ 5)‖]),
    positive_of_small hk n r (by linarith [sq_nonneg ‖rowSum (fun i => A i ^ 5)‖])⟩

end ConductorDescent.Interval.Small.Septet
