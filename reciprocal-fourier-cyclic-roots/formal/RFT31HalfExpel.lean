module

public import RFT31HalfCandidates
public import RFT31HalfDegree

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t v ω : ℂ} {m r p : ℕ} {S : Finset Label} {f : ℂ → ℂ}
variable {c : ZMod 5 → ℂ} {i : Fin 29} {b : Bool}

variable {a q : ℕ}

theorem progression (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (hq : 0 < q) (hv : IsPrimitiveRoot (t^78) q) (he : q = a*m)
    (hs : subtotal S p u ω t = 26*(r : ℂ))
    (j : ℕ) (hj : usable (78*a) m j) :
    subtotal S p u ω (t * ((t^78)^a)^j) = 26*(r : ℂ) := by
  have hn : 78*q = 78*a*m := by rw [he, Nat.mul_assoc]
  have ht : t ^ (78*q) = 1 := by rw [pow_mul, hv.pow_eq_one]
  have hc : (1+78*a*j) % 78 = 1 := by
    rw [Nat.mul_assoc]
    omega
  have hh := powers (Nat.mul_pos (by decide : 0 < 78) hq) (dvd_mul_right _ _)
    hu hw ht (show (1+78*a*j).Coprime (78*q) by rw [hn]; exact hj) hc hs
  rw [pow_add, pow_one, pow_mul t (78*a) j, pow_mul t 78 a] at hh
  exact hh

theorem small_order (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (ht : t ≠ 0) (hq : 0 < q) (hv : IsPrimitiveRoot (t^78) q)
    (i : Fin 29) (b : Bool) (hS : S.Nonempty) (hU : S ≠ Finset.univ)
    (hs : subtotal S (word i b) u ω t = 26*(r : ℂ)) : q ∣ 2 ∨ q ∣ 5 := by
  by_contra! h
  obtain ⟨a, m, he, hb⟩ := blocking_factor h.1 h.2
  have hz := IsPrimitiveRoot.pow hq hv he
  obtain ⟨hm, hh⟩ := options hb
  rcases hh with hf | ⟨J, hJ, hmem⟩
  · obtain ⟨j, _, hn⟩ := twist_failure hu hw ht hz hm i b hS hU r
    exact hn (progression hu hw hq hv he hs j (hf j))
  · have ha := at_most_four hu hw ht hz (by omega) i b hS hU r J
      (fun j hj => (hmem j hj).1)
      (fun j hj => progression hu hw hq hv he hs j (hmem j hj).2)
    omega

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
