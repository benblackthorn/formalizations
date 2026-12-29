module

public import RFCentralPrimeParseval
import RFFitJetIntegerCoefficients

public section

noncomputable section
namespace RF.Central11.CoefficientSaturation

open scoped BigOperators

/-- At one primitive character and at augmentation, equal integral reads
already imply equality of all eleven coefficients. -/
theorem w8_bank_equal_of_two_reads {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (a b : ZMod 11 → ℤ) (h0 : read q a 0 = read q b 0)
    (h1 : read q a 1 = read q b 1) : a = b := by
  let e : Fin 11 ≃ ZMod 11 := (ZMod.finEquiv 11).toEquiv
  let c (i : Fin 11) : ℤ := a (e i) - b (e i)
  rw [read_zero, read_zero] at h0
  have hs : (∑ j : ZMod 11, a j) = ∑ j : ZMod 11, b j := by
    exact_mod_cast h0
  have hsum (d : ZMod 11 → ℤ) : (∑ i : Fin 11, d (e i)) = ∑ j, d j :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hc : ∑ i : Fin 11, c i = 0 := by
    rw [show (∑ i, c i) = (∑ i : Fin 11, a (e i)) -
      ∑ i : Fin 11, b (e i) by simp only [c, Finset.sum_sub_distrib],
      hsum a, hsum b, hs, sub_self]
  have read_one (d : ZMod 11 → ℤ) :
      read q d 1 = ∑ i : Fin 11, (d (e i) : ℂ) * q ^ i.val := by
    unfold read character
    simp only [show (1 : ZMod 11).val = 1 by decide, pow_one]
    symm
    apply Fintype.sum_equiv e
    intro i
    change (d (e i) : ℂ) * q ^ i.val = q ^ i.val * (d (e i) : ℂ)
    exact mul_comm _ _
  rw [read_one a, read_one b] at h1
  have hz : ∑ i : Fin 11, (c i : ℂ) * q ^ i.val = 0 := by
    simp only [c, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, h1, sub_self]
  have h := RF.CyclicRootRoles.FitJets.cyclic_coefficients_zero
    (by decide : Nat.Prime 11) hq c hz hc
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  exact sub_eq_zero.mp (h i)

/-- The actual two signed integer banks cannot cancel with coefficients
11 and minus two when the first bank has a unit coefficient. -/
theorem w8_no_eleven_two_cancellation {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (e s : ZMod 11 → ℤ) (he : ∑ j, e j = 0) (hs : ∑ j, s j = 0)
    (hunit : ∃ j, e j = 1 ∨ e j = -1) :
    (11 : ℂ) * read q e 1 ≠ 2 * read q s 1 := by
  intro bad
  let a (j : ZMod 11) : ℤ := 11 * e j
  let b (j : ZMod 11) : ℤ := 2 * s j
  have scaled (n : ℤ) (f : ZMod 11 → ℤ) (k : ZMod 11) :
      read q (fun j => n * f j) k = (n : ℂ) * read q f k := by
    unfold read
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Int.cast_mul]
    ring
  have h0 : read q a 0 = read q b 0 := by
    change read q (fun j => 11 * e j) 0 = read q (fun j => 2 * s j) 0
    rw [scaled, scaled, read_zero, read_zero, he, hs]; simp
  have h1 : read q a 1 = read q b 1 := by
    change read q (fun j => 11 * e j) 1 = read q (fun j => 2 * s j) 1
    rw [scaled, scaled]
    simpa using bad
  have whole := w8_bank_equal_of_two_reads hq a b h0 h1
  obtain ⟨j, hj⟩ := hunit
  have h := congrFun whole j
  change 11 * e j = 2 * s j at h
  rcases hj with hj | hj <;> rw [hj] at h <;> omega

end RF.Central11.CoefficientSaturation
end
