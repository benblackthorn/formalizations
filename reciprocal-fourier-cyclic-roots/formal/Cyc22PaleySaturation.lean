module

public import Cyc22PaleyColours
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

private theorem square_cycle : ∀ k : F, k ≠ 1 → k^5 = 1 →
    ({1,k,k^2,k^3,k^4} : Keys) = colour false := by decide

private theorem stable_colour {P : Keys} {k : F} (hk : k ≠ 1) (hf : k^5 = 1)
    (h : ∀ x ∈ P, x*k ∈ P) (hp : P.card = 5) (hn : 0 ∉ P) :
    ∃ c, P = colour c := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < P.card by rw [hp]; decide)
  obtain ⟨c,hc⟩ := colour_cover u (fun e => hn (e ▸ hu))
  have ht (n : ℕ) : u * k^n ∈ P := by
    induction n with
    | zero => simpa using hu
    | succ n ih => rw [pow_succ,← mul_assoc]; exact h _ ih
  refine ⟨c,Eq.symm (Finset.eq_of_subset_of_card_le ?_ (by rw [hp,colour_card]))⟩
  have he : pushed (colour false) u = colour c := by
    rw [colour_push false c u hc]
    cases c <;> rfl
  rw [← he,← square_cycle k hk hf]
  intro i hi
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rw [mul_comm v u]
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · simpa using hu
  · simpa using ht 1
  · exact ht 2
  · exact ht 3
  · exact ht 4

/-- Two distinct equal-frequency arguments already force the complete
positive colour. Zero cannot occur in a nontrivial fibre. -/
theorem signs_of_collision {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {P N : Keys} (b : BalancedSigns P N) {t v : F} (htv : t ≠ v)
    (he : spectrum w P N t = spectrum w P N v) :
    (∃ c, P = colour c) ∧ t ≠ 0 := by
  have hf := sign_fibre hw b he
  have ht : t ≠ 0 := by
    intro h
    have hv : v = 0 := by simpa [h] using hf.symm
    exact htv (h.trans hv.symm)
  have hv : v ≠ 0 := by
    intro h
    exact ht (by simpa [h] using hf)
  have eq : pushed P t = pushed P v := by
    apply Finset.ext
    intro i
    rw [← pos_iff b ht,← pos_iff b hv,signed_eq hw he]
  have hk : t/v ≠ 1 := fun h => htv ((div_eq_one_iff_eq hv).mp h)
  have hd : (t/v)^5 = 1 := by rw [div_pow,hf,div_self (pow_ne_zero 5 hv)]
  refine ⟨stable_colour hk hd ?_ b.pos b.nz,ht⟩
  intro x hx
  have hu : x*t ∈ pushed P v := by
    rw [← eq]
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  obtain ⟨u,hu,he'⟩ := Finset.mem_image.mp hu
  have hm : x*(t/v) = u := by
    apply mul_right_cancel₀ hv
    rw [mul_assoc,div_mul_cancel₀ _ hv,he']
  exact hm.symm ▸ hu

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
