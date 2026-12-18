module

public import ConductorDescent.Boundary.Shortage
import ConductorDescent.Boundary.Splitting
import ConductorDescent.Interval.ShortLengths
import ConductorDescent.Interval.Realization

/-!
# The row inventory at eight

Over an odd multiple of three, a normalized row of eight letters
completes to three triangles.
The one containing the new occurrence can be rotated to start at one.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

universe w

variable {G : Type w} [Fintype G]
variable {k : ℕ} {X : Multiset ℂ}

/-- The alphabet has least prime three as soon as it is odd and contains
the cube roots. -/
theorem least_three (ko : Odd k) (dv : 3 ∣ k) : 3 = k.minFac := by
  have pos := Nat.le_of_dvd ko.pos dv
  exact Nat.le_antisymm
    (odd_ge_three (Nat.minFac_prime (by omega)) (ko.of_dvd_nat (Nat.minFac_dvd k)))
    (Nat.minFac_le_of_dvd (by decide) dv)

theorem three_cycles (ko : Odd k) (dv : 3 ∣ k) (cyc : Cycles k X) (size : X.card = 9) :
    ∃ a b c, X = cycleBag 3 a + (cycleBag 3 b + cycleBag 3 c) := by
  cases cyc with
  | nil => simp at size
  | @cons r a rp rd _ Y tail =>
    rw [Multiset.card_add, card_cycleBag] at size
    have lo := odd_ge_three rp (ko.of_dvd_nat rd)
    have ne : r ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ rp)
    obtain ⟨j, rj⟩ := ko.of_dvd_nat rd
    have even : Even Y.card := ⟨4 - j, by omega⟩
    obtain ⟨p, q, pp, qp, pd, qd, len, b, _, c, _, eq⟩ :=
      two_of_even ko (least_three ko dv) tail (by omega) even (by omega)
    have lp := odd_ge_three pp (ko.of_dvd_nat pd)
    have lq := odd_ge_three qp (ko.of_dvd_nat qd)
    exact ⟨a, b, c, by rw [eq, show r = 3 by omega, show p = 3 by omega,
      show q = 3 by omega]⟩

/-- The standard triangle. -/
theorem triangle (c : ℂ) :
    cycleBag 3 c = c ::ₘ (c * root 3) ::ₘ (c * root 3 ^ 2) ::ₘ 0 := by
  ext z
  simp only [cycleBag, count_rowBag, occurrences, Finset.card_filter, Fin.sum_univ_three,
    Multiset.count_cons, Multiset.count_zero]
  simp [eq_comm (a := z)]
  omega

/-- Changing the first vertex of a triangle. -/
theorem rotate_cycle {a z : ℂ} (hit : z ∈ cycleBag 3 a) : cycleBag 3 a = cycleBag 3 z := by
  have eq : z ^ 3 = a ^ 3 := cycle_power (by decide) hit
  by_cases az : a = 0
  · rw [az, zero_pow (by decide : 3 ≠ 0)] at eq
    rw [az, eq_zero_of_pow_eq_zero eq]
  have nz : z ≠ 0 := fun e => pow_ne_zero 3 az
    (eq.symm.trans ((congrArg (· ^ 3) e).trans (zero_pow (by decide))))
  have na := Multiset.Nodup.map (cycle_entry_injective (by decide : Nat.Prime 3) az)
    Finset.univ.nodup
  have nb := Multiset.Nodup.map (cycle_entry_injective (by decide : Nat.Prime 3) nz)
    Finset.univ.nodup
  apply (Multiset.Nodup.ext na nb).mpr
  intro x
  exact ⟨fun h => cycle_mem (by decide) nz ((cycle_power (by decide) h).trans eq.symm),
    fun h => cycle_mem (by decide) az ((cycle_power (by decide) h).trans eq)⟩

/-- After removing the attached occurrence, there are two marked
letters and two freely rotated full triangles. -/
theorem inventory (ko : Odd k) (dv : 3 ∣ k) (n : Fintype.card G = 8) {A : G → ℂ}
    (row : IsRow k A) (sum : rowSum A = -1) :
    ∃ a b, rowBag A = root 3 ::ₘ (root 3 ^ 2) ::ₘ (cycleBag 3 a + cycleBag 3 b) := by
  let X := (1 : ℂ) ::ₘ rowBag A
  have letters : AllLetters k X := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | h
    · exact one_pow k
    · exact letters_rowBag _ row _ h
  have size : X.card = 9 := by
    simp [X, n]
  have cyc := short_zero_cycles ko (least_three ko dv) X letters (by omega)
    (by simp [X, show (rowBag A).sum = -1 from sum])
  obtain ⟨a, b, c, eq⟩ := three_cycles ko dv cyc size
  have base : ∃ u v, X = cycleBag 3 1 + (cycleBag 3 u + cycleBag 3 v) := by
    have hit : (1 : ℂ) ∈ X := Multiset.mem_cons_self _ _
    rw [eq] at hit
    rcases Multiset.mem_add.mp hit with l | r
    · exact ⟨b, c, by rw [eq, rotate_cycle l]⟩
    rcases Multiset.mem_add.mp r with m | n
    · exact ⟨a, c, by rw [eq, rotate_cycle m, add_left_comm]⟩
    · exact ⟨a, b, by rw [eq, rotate_cycle n, add_comm (cycleBag 3 b), add_left_comm]⟩
  obtain ⟨u, v, huv⟩ := base
  refine ⟨u, v, ?_⟩
  simpa only [X, triangle 1, one_mul, Multiset.cons_add, zero_add, Multiset.cons_inj_right]
    using huv

end ConductorDescent.Interval.Triangles
