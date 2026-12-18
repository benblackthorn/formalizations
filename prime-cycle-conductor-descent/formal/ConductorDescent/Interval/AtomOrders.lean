module

public import ConductorDescent.Interval.AtomSizes
import Mathlib.GroupTheory.Sylow

/-!
# The three small time groups

At order 51 both Sylow numbers are one. The quotient by either Sylow
subgroup is cyclic, so every commutator belongs to both, and hence is
trivial. The other two orders are prime.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {p : ℕ} {G : Type u} [Group G] [Fintype G]

private theorem factor {u v : ℕ} [pu : Fact u.Prime] [pv : Fact v.Prime]
    (n : Nat.card G = u * v) (ne : u ≠ v)
    (bad : ¬ v ≡ 1 [MOD u]) :
    ∃ H : Subgroup G, Nat.card H = u ∧ ∀ x y : G, (x * y)⁻¹ * (y * x) ∈ H := by
  obtain ⟨P⟩ := Sylow.nonempty (p := u) (G := G)
  let H : Subgroup G := P
  have pow : u ^ (u * v).factorization u = u := by
    rw [Nat.factorization_mul pu.out.ne_zero pv.out.ne_zero, pu.out.factorization,
      pv.out.factorization]
    simp [ne]
  have card : Nat.card H = u := P.card_eq_multiplicity.trans (by rw [n, pow])
  have index : H.index = v := by
    have h := H.card_mul_index
    rw [n, card] at h
    exact Nat.eq_of_mul_eq_mul_left pu.out.pos h
  have div : Nat.card (Sylow u G) ∣ v := index ▸ P.card_dvd_index
  have count := (Nat.dvd_prime pv.out).mp div
  have one := count.resolve_right fun h => bad (h ▸ card_sylow_modEq_one u G)
  have : Subsingleton (Sylow u G) := (Nat.card_eq_one_iff_unique.mp one).1
  have : H.Normal := P.normal_of_subsingleton
  have cyclic : IsCyclic (G ⧸ H) := isCyclic_of_prime_card (H.index_eq_card.symm.trans index)
  refine ⟨H, card, fun x y => QuotientGroup.eq.mp ?_⟩
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
  exact isMulCommutative_iff.mp cyclic.isMulCommutative _ _

omit [Fintype G] in
private theorem of_prime (prime : p.Prime) (n : Nat.card G = p) :
    ∀ x y : G, x * y = y * x := by
  have : Fact p.Prime := ⟨prime⟩
  exact isMulCommutative_iff.mp (isCyclic_of_prime_card n).isMulCommutative

theorem commutative (pp : p.Prime) (lo : 11 ≤ p) (hi : p ≤ 17)
    (n : Fintype.card G = 4 * p - 1) : ∀ x y : G, x * y = y * x := by
  rw [← Nat.card_eq_fintype_card] at n
  rcases orders pp lo hi with rfl | rfl | rfl
  · exact of_prime (p := 43) (by decide) n
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    obtain ⟨H, h, a⟩ := factor (u := 3) (v := 17) n (by decide) (by decide)
    obtain ⟨K, k, b⟩ := factor (u := 17) (v := 3) n (by decide) (by decide)
    have dis : Disjoint H K := Subgroup.disjoint_of_coprime_natCard (by rw [h, k]; decide)
    exact fun x y => inv_mul_eq_one.mp (Subgroup.disjoint_def.mp dis (a x y) (b x y))
  exact of_prime (p := 67) (by decide) n

end ConductorDescent.Interval.Atom
