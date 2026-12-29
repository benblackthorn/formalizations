module

public import Cyc22DigitsLabelCentralSmall

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C D : Keys} {i d : ℕ}

/-- Weighted power moment on a residue subset. -/
@[expose] def mom (D : Keys) (f : F → F) (i : ℕ) : F := ∑ x ∈ D, f x * x^i

/-- Unweighted power moment on the same subset. -/
abbrev power (D : Keys) := mom D (fun _ => 1)

/-- Taking the cut in degree 3-d leaves the two ordinary
coefficients in degrees 0 and d. -/
theorem rows (p : Pencil C D 8 3) (hd : d = 1 ∨ d = 2) :
    ∃ α β : F, ¬(α = 0 ∧ β = 0) ∧
      (∀ u ∈ C ∩ D, α + β * u^d = 0) ∧
      ∀ (f : F → F) (i : ℕ), (∀ x, x ∉ C ∪ D → f x = 0) →
      (∀ {P : Polynomial F}, P.degree < ((8 : ℕ) : WithBot ℕ) →
        (∑ x : F, P.eval x * (f x * x^i)) = 0) →
      α * mom D f i + β * mom D f (d+i) = 0 := by
  obtain ⟨P,Q,hp,hq,ha,hb,hn,hk⟩ := p (3-d)
  have he := two_terms hq hd hk
  refine ⟨Q.coeff 0,Q.coeff d,?_,?_,?_⟩
  · rintro ⟨h₀,h₁⟩
    obtain ⟨x,hx⟩ := has_value hn hq
    apply hx
    rw [he,h₀,h₁,zero_mul,zero_add]
  · intro u hu
    rw [← he]
    exact on_overlap ha hb hu
  · intro f i hh hz
    have h := restrict_sum ha hb (fun x => f x * x^i)
      (fun x hx => by rw [hh x hx,zero_mul]) (hz hp)
      (hz (hq.trans_le (WithBot.coe_le_coe.mpr (by decide))))
    rw [mom,mom,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro x _
    rw [he,pow_add]
    ring

theorem full_row (p : Pencil C D 8 3) (hf : C ∪ D = Finset.univ)
    (hd : d = 1 ∨ d = 2) (hi : i ≤ 2) (hc : D.card = 5) :
    5 * power D (d+i) = power D d * power D i := by
  obtain ⟨a,b,hn,_,hr⟩ := rows p hd
  have ht (k : ℕ) (hk : k ≤ 2) : a * power D k + b * power D (d+k) = 0 := by
    apply hr
    · intro x hx
      exact False.elim (hx (hf.symm ▸ Finset.mem_univ x))
    · intro P hp
      simp only [one_mul]
      exact field_zero hp (by decide) k (by omega)
  have h₀ := ht 0 (by decide)
  have hz : power D 0 = 5 := by simp [power,mom,hc]
  rw [hz,Nat.add_zero] at h₀
  have hb : b ≠ 0 := by
    intro he
    rw [he,zero_mul,add_zero] at h₀
    exact hn ⟨(mul_eq_zero.mp h₀).resolve_right (by decide),he⟩
  apply mul_left_cancel₀ hb
  calc
    _ = (a * power D i + b * power D (d+i)) * 5 - a * 5 * power D i := by ring
    _ = _ := by rw [ht i hi,zero_mul,eq_neg_of_add_eq_zero_left h₀]; ring

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
