module

public import RFT31LastTwist
public import RFT31ShortIndicator

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus

variable {ι : Type} {s : Finset ι} {x : ι → ℕ} {q : ℤ} {ξ : ℂ}

theorem supported {k : ℕ} (hξ : IsPrimitiveRoot ξ conductor)
    (h : factor (ξ^k) steps ≠ 0) : k.Coprime conductor := by
  have h2 := prime_test (a := 390) (by decide : Nat.Prime 2) (by decide) rfl hξ h
  have h3 := prime_test (a := 260) (by decide : Nat.Prime 3) (by decide) rfl hξ h
  have h5 := prime_test (a := 156) (by decide : Nat.Prime 5) (by decide) rfl hξ h
  have h13 := prime_test (a := 60) (by decide : Nat.Prime 13) (by decide) rfl hξ h
  change k.Coprime (2*2*3*5*13)
  simp only [Nat.coprime_mul_iff_right, and_self]
  exact ⟨⟨⟨h2, h3⟩, h5⟩, h13⟩

theorem unweighted (hξ : IsPrimitiveRoot ξ conductor) (n : ℕ) :
    (∑ k ∈ Finset.range conductor, (ξ^k)^n) = (conductor : ℂ) * (atom n : ℂ) := by
  have hh : (ξ^n)^conductor = 1 := by rw [pow_flip, hξ.pow_eq_one, one_pow]
  have h := ShortRelation.geometric (by decide : 0 < conductor) hh (one_pow conductor)
  simp only [div_one, hξ.pow_eq_one_iff_dvd] at h
  rw [show (∑ k ∈ Finset.range conductor, (ξ^k)^n) =
    ∑ k ∈ Finset.range conductor, (ξ^n)^k from
      Finset.sum_congr rfl fun k _ => pow_flip ξ k n, h]
  by_cases hd : conductor ∣ n <;> simp [atom, hd]

theorem weighted (hξ : IsPrimitiveRoot ξ conductor) (L : List ℕ) (n : ℕ) :
    (∑ k ∈ Finset.range conductor, factor (ξ^k) L * (ξ^k)^n) =
      (conductor : ℂ) * ((diff atom L n : ℤ) : ℂ) := by
  induction L generalizing n with
  | nil => simpa only [factor, List.map_nil, List.prod_nil, one_mul, diff]
      using unweighted hξ n
  | cons a L ih =>
    rw [diff, Int.cast_sub, mul_sub, ← ih (n+a), ← ih n, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [show factor (ξ^k) (a::L) = ((ξ^k)^a - 1)*factor (ξ^k) L by
      simp only [factor, List.map_cons, List.prod_cons], pow_add]
    ring

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
