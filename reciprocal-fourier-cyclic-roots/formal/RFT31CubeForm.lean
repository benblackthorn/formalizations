module

public import RFT31CubeClauses
public import RFT31PeelRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

variable {u v : ℂ}

/-- An integral linear combination of one and the root times the stated factor. -/
@[expose] def shape (u v x : ℂ) : Prop :=
  ∃ a b : ℤ, x = ((a : ℂ) + (b : ℂ) * u) * v

theorem plus_shape (ha : shape u v x) (hb : shape u v y) : shape u v (x + y) := by
  obtain ⟨a, b, rfl⟩ := ha
  obtain ⟨c, d, rfl⟩ := hb
  refine ⟨a+c, b+d, ?_⟩
  rw [Int.cast_add, Int.cast_add]
  ring

theorem cubic_shape (hu : IsPrimitiveRoot u 3) (hv : v ≠ 0)
    (hx : x ^ 3 = v ^ 3) (m : ℤ) : shape u v ((m : ℂ) * x) := by
  have ht : (x / v) ^ 3 = 1 := by rw [div_pow, hx, div_self (pow_ne_zero 3 hv)]
  obtain ⟨k, hk, he⟩ := hu.eq_pow_of_pow_eq_one ht
  have hh : x = u ^ k * v := (div_eq_iff hv).mp he.symm
  rw [hh]
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | rfl
  · exact ⟨m, 0, by simp⟩
  · exact ⟨0, m, by simp [mul_assoc]⟩
  · refine ⟨-m, -m, ?_⟩
    rw [Int.cast_neg]
    linear_combination ((m : ℂ)*v) * triangle hu

theorem sum_shape (hu : IsPrimitiveRoot u 3) (hv : v ≠ 0)
    (e : Packet s) (S : Finset e.Label) (hs : ∀ i ∈ S, e.phase i ^ 3 = v ^ 3) :
    shape u v (weighted S e.coeff e.phase) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp [weighted]⟩
  | insert i S hi ih =>
    rw [weighted, Finset.sum_insert hi]
    exact plus_shape (cubic_shape hu hv (hs i (Finset.mem_insert_self i S)) _)
      (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

theorem sector_shape (hu : IsPrimitiveRoot u 3) (e : Packet s) {c : ℂ}
    (hc : c ∈ classes e) :
    ∃ v : ℂ, v ^ (3 ^ (s+1)) = 1 ∧ shape u v (sector e c) := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
  refine ⟨e.phase i, e.roots i hi, ?_⟩
  apply sum_shape hu (CongruenceTorus.torsion_ne (phase_order e i hi))
  exact fun j hj => (Finset.mem_filter.mp hj).2

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
