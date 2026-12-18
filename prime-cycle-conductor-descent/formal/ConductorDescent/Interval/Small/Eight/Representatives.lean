module

public import ConductorDescent.Interval.Small.Eight.Partner

/-!
# The three phase representatives and their cubes
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {ξ : ℂ} {n : ℕ}
open Strict Time
open NineSites (entry probeWeight tested)


namespace Letters

variable (s : Letters ξ A)

/-- The three phases 1, a and b corresponding to the parts of the negative list. -/
@[expose]
noncomputable def phases (i : Fin 3) : ℂ :=
  if i = 0 then 1 else if i = 1 then s.a else s.b

theorem blocks (h : IsPrimitiveRoot ξ 105) (eq : s.n = 700) (i : Fin 8) :
    A (s.site i) ^ 105 = s.phases (part i) ^ 105 := by
  have w : word 700 i.val / 105 = (part i).val := by fin_cases i <;> decide
  rw [s.powers h,eq,w]
  have e : ∀ j : Fin 3, NineSites.base s.a s.b j.val = s.phases j := by
    intro j
    fin_cases j <;> simp [phases,NineSites.base]
  rw [e]

theorem cubes (h : IsPrimitiveRoot ξ 105) (eq : s.n = 700) (i : Fin 8) :
    A (s.site i) ^ 3 = s.phases (part i) ^ 3 := by
  have w : word 700 i.val / 105 = (part i).val := by fin_cases i <;> decide
  have dv : 105 ∣ word 700 i.val % 105 * 3 := by fin_cases i <;> decide
  rw [s.letters,eq,NineSites.read,mul_pow,← pow_mul,letter_of_dvd dv h.pow_eq_one,
    mul_one,w]
  generalize part i = j
  fin_cases j <;> simp [phases,NineSites.base]

theorem valid (ha : IsRow k A) (eq : s.n = 700) : s.a ∈ roots k ∧ s.b ∈ roots k := by
  have a := ha (s.site 2)
  have b := ha (s.site 5)
  rw [s.letters,eq,show word 700 (2 : Fin 8).val = 105 by decide,NineSites.read_first] at a
  rw [s.letters,eq,show word 700 (5 : Fin 8).val = 210 by decide,NineSites.read_second] at b
  exact ⟨a,b⟩

theorem single_color (h : IsPrimitiveRoot ξ 105) (eq : s.n = 0) (x : G) :
    A x ^ 105 = 1 := letter_of_dvd (by decide : 3 ∣ 105) (s.ternary h eq x)

end Letters

end ConductorDescent.Interval.Small.EightSites
