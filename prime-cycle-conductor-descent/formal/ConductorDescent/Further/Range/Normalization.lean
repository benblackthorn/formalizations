module

public import ConductorDescent.Further.Range.BothPositive
public import ConductorDescent.Further.Range.Mixed
public import ConductorDescent.Further.Family.Projection
import ConductorDescent.Interval.SignedRows
import ConductorDescent.Interval.EndpointRows
import ConductorDescent.Interval.ShortRows

/-!
# Normalizing the rows and realizing the partitions

The sign argument uses the row and lag splittings together.
The prescribed prime is unique, independent of the initial pair
and of the choice of any occurrence partition.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

open Finset

variable {d j : ℕ} {S T F : Finset ℂ}

open Family

variable [Fintype G] [Group G]

theorem signed_rows (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (size : 1 < Fintype.card G) (small : InPrimaryRange p (Fintype.card G + 1))
    (pair : (A, B) ∈ legendrePairs k G)
    (l : rowSum A = -1 ∨ rowSum A = 1) (v : rowSum B = -1 ∨ rowSum B = 1) :
    ∃ r, Nat.Prime r ∧ r ∣ k ∧ Minus k r A ∧ Minus k r B ∧
      ∀ t : G, t ≠ 1 → Uniform k r (rowBag (correctedList A B t)) := by
  have ko := odd_of_least least (by omega)
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  have first := list_limits ko least lo small pair
  have second := list_limits ko least lo small (swap_pair pair)
  obtain ⟨r, rp, rd, a⟩ := alternatives first pp size l
  obtain ⟨q, qp, qd, b⟩ := alternatives second pp size v
  have short := small.short lo
  rcases a with a | a <;> rcases b with b | b
  · have eq := single_divisor least (Nat.succ_pos _) (by omega)
      rp rd a.length qp qd b.length
    subst q
    exact ⟨r, rp, rd, a, b, negative_lags first pair.2.1 rp rd a b⟩
  · exact (different_signs first pair.2.1 size rp rd a qp qd b).elim
  · exact (different_signs second pair.1 size qp qd b rp rd a).elim
  have eq := single_divisor (n := Fintype.card G - 1) least (by omega) (by omega)
    rp rd a.length qp qd b.length
  subst q
  exact (both_positive first pp pair.2.1 size rp rd a b).elim

theorem phase_and_split (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (size : 1 < Fintype.card G) (small : InPrimaryRange p (Fintype.card G + 1))
    (pair : (A, B) ∈ legendrePairs k G) :
    ∃ r, Nat.Prime r ∧ r ∣ Fintype.card G + 1 ∧ r ∣ k ∧
      ∃ a b, IsUniqueNormalizingPhase k A a ∧ IsUniqueNormalizingPhase k B b ∧
        (phase a A, phase b B) ∈ normalizedPairs k G ∧
        Partitions ((Fintype.card G + 1) / r) r (phase a A, phase b B) := by
  obtain ⟨a, ha, b, hb, ph, l, v⟩ := signed_inputs hk least lo pair
  obtain ⟨r, rp, rd, u, w, lists⟩ := signed_rows hk least lo size small ph l v
  have len := (Nat.div_mul_cancel u.length).symm
  refine ⟨r, rp, u.length, rd, a, b, unique_phase ha u.1, unique_phase hb w.1,
    ⟨ph, u.1, w.1⟩, realize (by omega : k ≠ 0) rp u.2 ?_,
    realize (by omega : k ≠ 0) rp w.2 ?_, fun t ne =>
      realize (by omega : k ≠ 0) rp (lists t ne) ?_⟩
  · rwa [Fintype.card_option]
  · rwa [Fintype.card_option]
  rw [Fintype.card_sum, Fintype.card_option, ← two_mul, mul_assoc, Nat.div_mul_cancel u.length]

omit [Group G] in
theorem one_phase {a : ℂ} (unique : IsUniqueNormalizingPhase k A a)
    (sum : rowSum A = -1) : phase a A = A := by
  have eq : (1 : ℂ) = a := unique.2.2 1 (one_pow k) (by rwa [rowSum_phase, one_mul])
  funext x
  simp [← eq, phase]

theorem project_pair (pos : 0 < k) (rp : r.Prime) (rd : r ∣ k)
    {P : OrderedRows G} (sol : P ∈ normalizedPairs k G) (part : Partitions h r P) :
    (primaryProjection k r ∘ P.1, primaryProjection k r ∘ P.2) ∈
      normalizedPairs (r ^ k.factorization r) G := by
  obtain ⟨rows, cut⟩ := project pos rp rd ⟨sol.1.1, sol.1.2.1⟩ part
  let U : SiteHeights G := (fun _ => 0, fun _ => 0)
  have solution := weighted_pair rp.one_lt (pow_ne_zero _ rp.ne_zero) rows cut U
    (by rintro (_ | x) (_ | y) _ <;> rfl) (by rintro (_ | x) (_ | y) _ <;> rfl)
    (by rintro t ((_ | x) | (_ | x)) ((_ | y) | (_ | y)) _ <;> rfl) 1 norm_one
  apply normalized _ rows.1 rows.2
  simpa only [rephase, one_zpow, mul_one] using solution


end ConductorDescent.Further.Range
