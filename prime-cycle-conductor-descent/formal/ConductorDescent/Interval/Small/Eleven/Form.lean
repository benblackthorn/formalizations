module

public import ConductorDescent.Interval.Small.Eleven.Translate

/-!
# Permuting a test vector by a unit modulo eleven
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
open scoped Fin.CommRing

variable {D : ℕ} [NeZero D]
variable {W : G → ℂ} {g : Fin 11 ≃ G}
variable {C : Grid D} {e : Word D} {j b : Fin D}


theorem permute (a : Fin 11) (ha : a ≠ 0) (f : Fin 11 → ℂ) : ∑ x, f (a*x) = ∑ x, f x := by
  have h : ∀ a : Fin 11, a ≠ 0 → ∀ i l : Fin 11, a*i = a*l → i = l := by decide
  have inj : Function.Injective (fun x => a*x) := fun i l => h a ha i l
  exact Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)) f

/-- Test vector at frequency j after multiplying the time coordinate by a. -/
@[expose]
noncomputable def test (g : Fin 11 ≃ G) (C : Grid D) (j : Fin D) (a : Fin 11) (x : G) :=
  vector C j (a * g.symm x)

omit [Group G] [NeZero D] in
theorem test_square (g : Fin 11 ≃ G) (C : Grid D) (j : Fin D) (a : Fin 11) (ha : a ≠ 0) :
    square (test g C j a) = ∑ x, vector C j x * star (vector C j x) := by
  rw [square,← g.sum_comp]
  simp only [test,Equiv.symm_apply_apply]
  exact permute a ha (fun x => vector C j x * star (vector C j x))

/-- Sum of vector correlations at scaled lags weighted by the encoded wave at frequency j. -/
@[expose]
noncomputable def response (C : Grid D) (e : Word D) (j b : Fin D) (a : Fin 11) :=
  ∑ t, ∑ x, vector C j x * star (vector C j (x + a*t)) * digit j b (e t)

omit [NeZero D] in
theorem test_form (cg : Chart g) (C : Grid D) (a : Fin 11) (ha : a ≠ 0)
    (eq : ∀ t, W (g t) = digit j b (e t)) :
    form W (test g C j a) = response C e j b a := by
  rw [form,← g.sum_comp,response,sum_comm (f := fun t x =>
    vector C j x * star (vector C j (x + a*t)) * digit j b (e t))]
  conv_rhs => rw [← permute a ha]
  apply sum_congr rfl
  intro i _
  rw [← g.sum_comp,← Equiv.sum_comp (Equiv.addLeft i)]
  apply sum_congr rfl
  intro t _
  simp only [test,Equiv.coe_addLeft,Equiv.symm_apply_apply,mul_add]
  rw [cg i t,inv_mul_cancel_left,eq]

end ConductorDescent.Interval.Small.ElevenSites
