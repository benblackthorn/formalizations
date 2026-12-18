module

public import ConductorDescent.Interval.Small.Eight.Letters
public import ConductorDescent.Interval.Small.Eight.LagCount
import ConductorDescent.Interval.PowerImages

/-!
# The two exceptional products of an isolated singleton
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {ξ : ℂ} {n : ℕ}
open Strict Time
open NineSites (entry probeWeight tested)


theorem disjoint (ho : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (ne : a ^ 105 ≠ b ^ 105) : a ^ 105 / b ^ 105 ≠ b ^ 105 / a ^ 105 := by
  have x := letter_ne_zero ho.pos.ne' ha
  have y := letter_ne_zero ho.pos.ne' hb
  have xr := pow_ne_zero 105 x
  have yr := pow_ne_zero 105 y
  intro eq
  have one : (a / b) ^ 105 = 1 := by
    apply coprime_roots (Nat.coprime_two_left.mpr ho)
    · rw [div_pow,pow_two]
      conv_lhs => rhs; rw [eq]
      field_simp
    · rw [div_eq_mul_inv,← star_eq_inv ho.pos.ne' hb]
      exact letter_pow (letter_product_star ha hb)
  rw [div_pow] at one
  exact ne ((div_eq_one_iff_eq yr).mp one)

namespace Letters

variable (s : Letters ξ A)

omit [Group G] in
theorem powers (h : IsPrimitiveRoot ξ 105) (i : Fin 8) :
    A (s.site i) ^ 105 = NineSites.base s.a s.b (word s.n i.val / 105) ^ 105 := by
  rw [s.letters,NineSites.read,mul_pow,← pow_mul,mul_comm _ 105,pow_mul,h.pow_eq_one,
    one_pow,mul_one]

omit [Group G] in
theorem legal (ha : IsRow k A) (eq : s.n = 716) : s.a ∈ roots k := by
  have h := ha (s.site 1)
  rw [s.letters,eq,show word 716 (1 : Fin 8).val = 105 by decide,NineSites.read_first] at h
  exact h

omit [Group G] in
theorem singleton (h : IsPrimitiveRoot ξ 105) (eq : s.n = 716) (x : G) :
    A x ^ 105 = if x = s.site 0 then 1 else s.a ^ 105 := by
  obtain ⟨i,rfl⟩ := s.site.surjective x
  have ix : word 716 i.val / 105 = if i = 0 then 0 else 1 := by fin_cases i <;> decide
  rw [s.powers h,eq,ix,s.site.apply_eq_iff_eq]
  split <;> simp [NineSites.base]

end Letters

end ConductorDescent.Interval.Small.EightSites
