module

public import ConductorDescent.Interval.NineteenLong
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# Counting the phases left by a power projection

Projection counts every occurrence, adding multiplicities at equal images. When the
exponent is prime, only the cycles of its length contribute to
the sum. Retain their phases with multiplicity.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

/-- One projected phase per cycle of the designated length,
including an upper bound for the original base count. -/
theorem phase_list (hk : k ≠ 0) (sp : s.Prime) (pack : Packing k X L) :
    ∃ D : Multiset ℂ, D.card = L.count s ∧
      (X.map (· ^ s)).sum = (s : ℂ) * D.sum ∧
      powerCount s 1 X + L.count s ≤ L.length + s * D.count 1 ∧
      ∀ z ∈ D, ∃ a ∈ roots k, z = a ^ s ∧ cycleBag s a ≤ X := by
  induction pack with
  | nil => exact ⟨0, by simp [powerCount]⟩
  | @cons p a X L pp pd ha tail ih =>
    obtain ⟨D,size,sum,low,origin⟩ := ih
    have rest (z) (hz : z ∈ D) :
        ∃ b ∈ roots k, z = b ^ s ∧ cycleBag s b ≤ cycleBag p a + X := by
      obtain ⟨b,hb,eq,sub⟩ := origin z hz
      exact ⟨b,hb,eq,sub.trans le_add_self⟩
    by_cases same : p = s
    · subst p
      refine ⟨a ^ s ::ₘ D, by simp [size], ?_, ?_, ?_⟩
      · rw [Multiset.map_add, Multiset.sum_add, collapse sp, sum, Multiset.sum_cons, mul_add]
      · simp only [powerCount_add, count_full sp (dvd_refl s), List.count_cons,
          beq_self_eq_true, ite_true, List.length_cons, Multiset.count_cons, Nat.mul_add]
        by_cases e : a ^ s = 1
        · simp only [e, ↓reduceIte, Nat.mul_one]
          omega
        simp only [e, Ne.symm e, ↓reduceIte, Nat.mul_zero]
        omega
      intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | mem
      · exact ⟨a,ha,rfl,le_self_add⟩
      exact rest z mem
    refine ⟨D, by simp [same, size], ?_, ?_, rest⟩
    · rw [Multiset.map_add, Multiset.sum_add, off_block pp pd ha
        ((Nat.coprime_primes sp pp).mpr (Ne.symm same)), zero_add, sum]
    have top := powerCount_other hk sp pp same 1 ha
    simp only [powerCount_add, List.count_cons, beq_iff_eq, same, ite_false, List.length_cons]
    omega

theorem units_sum (all : ∀ z ∈ X, z = 1) : X.sum = (X.card : ℂ) := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a X ih =>
    rw [Multiset.sum_cons, ih (fun z hz => all z (Multiset.mem_cons_of_mem hz)),
      all a (Multiset.mem_cons_self _ _), Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      add_comm]

theorem extra_phase (hk : k ≠ 0) (sp : s.Prime) (pack : Packing k X L)
    (mem : s ∈ L) (low : L.length ≤ powerCount s 1 X)
    (small : (X.map (· ^ s)).sum.re < (s : ℝ)) :
    2 ≤ L.count s ∧ ∃ z ∈ roots k, z ^ s ≠ 1 ∧ cycleBag s z ≤ X := by
  obtain ⟨D,size,sum,cap,origin⟩ := phase_list hk sp pack
  have pos := List.count_pos_iff.mpr mem
  have unit : 1 ∈ D := by
    apply Multiset.count_pos.mp
    by_contra! n
    rw [show D.count 1 = 0 by omega, mul_zero] at cap
    omega
  obtain ⟨w,hw,ne⟩ : ∃ w ∈ D, w ≠ 1 := by
    by_contra! all
    rw [sum, units_sum all, size, ← Nat.cast_mul, Complex.natCast_re] at small
    exact small.not_ge (by exact_mod_cast Nat.le_mul_of_pos_right s pos)
  obtain ⟨z,hz,rfl,sub⟩ := origin w hw
  refine ⟨?_,z,hz,ne,sub⟩
  have high := Multiset.toFinset_card_le D
  have enough : 1 < D.toFinset.card := one_lt_card.mpr
    ⟨_, Multiset.mem_toFinset.mpr hw, _, Multiset.mem_toFinset.mpr unit, ne⟩
  omega

end ConductorDescent.Interval.Nineteen
