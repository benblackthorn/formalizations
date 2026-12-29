module

public import RFT41C14BoundaryMoment

public section

/- Equal keys on opposite shores are allowed. Center at the mean
   of the three short singleton keys, not an arbitrary origin. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

/-- Signed character sum centred at the specified residue. -/
@[expose] def test (q : ℂ) (Z : Layer) (m u : K) : ℂ :=
  ∑ t, (stripe Z t:ℂ) * ψ q (u*(t-m))

/-- Signed second moment about a residue modulo seven. -/
@[expose] def second (Z : Layer) (m : K) : K :=
  ∑ t, (stripe Z t:K)*(t-m)^2

theorem centered (Z : Layer) (m : K) (size : Z.card = 3) (c : (∑ t ∈ Z,(t-m)) = 0) :
    (∑ t : K, (stripe Z t:K)) = 1 ∧
    (∑ t : K, (stripe Z t:K)*(t-m)) = 0 ∧
    second Z m = -2*(∑ t ∈ Z,(t-m)^2) := by
  have tr (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 5) : (∑ t : K, (t-m)^k) = 0 := by
    let e : Equiv.Perm K :=
      { toFun := fun t => t-m, invFun := fun t => t+m
        left_inv := fun t => sub_add_cancel t m
        right_inv := fun t => add_sub_cancel_right t m }
    rw [← power_sum lo hi]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have y : (∑ t : K,(t-m)) = 0 := by simpa using tr 1 le_rfl (by decide)
  refine ⟨?_,?_,?_⟩
  · have s := stripe_sum Z (fun _ => (1:K))
    have e : (7:K)-2*3 = 1 := by decide
    have f : (∑ _ : K, (1:K)) - 2 * (∑ _ ∈ Z,(1:K)) = 1 := by
      simpa [ZMod.card,size] using e
    simpa using s.trans f
  · rw [stripe_sum,y,c,mul_zero,sub_zero]
  · rw [second,stripe_sum,tr 2 (by decide) (by decide),zero_sub,neg_mul]

theorem test_square (hq : IsPrimitiveRoot q 14) (Z : Layer) (m : K)
    (size : Z.card = 3) (c : (∑ t ∈ Z,(t-m)) = 0) (u v : K) :
    Lift q 2 (test q Z m u * test q Z m v)
      (test q Z m (-u) * test q Z m (-v)) ((u^2+v^2)*second Z m) := by
  obtain ⟨s0,s1,_⟩ := centered Z m size c
  have inner (e : K) :
      Lift q 2 (ψ q e * test q Z m v) (ψ q (-e) * test q Z m (-v)) (e^2 + v^2*second Z m) := by
    have t := Lift.sum _ _ _ fun i =>
      (Lift.atom q 2 (e+v*(i-m))).scale (stripe Z i)
    have a : (∑ i, (stripe Z i:ℂ) * ψ q (e+v*(i-m))) =
        ψ q e * test q Z m v := by
      rw [test,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [ψ_add hq]; ring
    have a' : (∑ i, (stripe Z i:ℂ) * ψ q (-(e+v*(i-m)))) =
        ψ q (-e) * test q Z m (-v) := by
      rw [test,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show -(e+v*(i-m)) = -e+(-v)*(i-m) by ring,ψ_add hq]
      ring
    have b : (∑ i, (stripe Z i:K)*(e+v*(i-m))^2) =
        e^2 + v^2*second Z m := by
      calc
        _ = e^2 * (∑ i, (stripe Z i:K)) +
            (2*e*v) * (∑ i, (stripe Z i:K)*(i-m)) + v^2*second Z m := by
          rw [second,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
            ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [s0,s1]; ring
    rw [a,a',b] at t
    exact t
  have t := Lift.sum _ _ _ fun i => (inner (u*(i-m))).scale (stripe Z i)
  have a : (∑ i, (stripe Z i:ℂ) * (ψ q (u*(i-m)) * test q Z m v)) =
      test q Z m u * test q Z m v := by
    conv_rhs => lhs; rw [test]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have a' : (∑ i, (stripe Z i:ℂ) * (ψ q (-(u*(i-m))) * test q Z m (-v))) =
      test q Z m (-u) * test q Z m (-v) := by
    conv_rhs => lhs; rw [test]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [neg_mul]; ring
  have b : (∑ i, (stripe Z i:K)*((u*(i-m))^2+v^2*second Z m)) =
      (u^2+v^2)*second Z m := by
    calc
      _ = u^2*(∑ i, (stripe Z i:K)*(i-m)^2) + (v^2*second Z m)*(∑ i, (stripe Z i:K)) := by
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [s0,second]; ring
  rw [a,a',b] at t
  exact t

theorem short_moment (hq : IsPrimitiveRoot q 14) (Z : Layer) (m : K)
    (size : Z.card = 3) (c : (∑ t ∈ Z,(t-m)) = 0) (i j p r : K)
    (ne : i ≠ j) (pr : p ≠ r)
    (det : test q Z m (i-p) * test q Z m (j-r) -
      test q Z m (i-r) * test q Z m (j-p) = 0) : (∑ t ∈ Z,(t-m)^2) = 0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have d := test_square hq Z m size c
  have a := ((d (i-p) (j-r)).sub (d (i-r) (j-p))).digit hq (by decide) (by decide) det
  have e : 2 * (i-j) * (r-p) * second Z m = 0 := by
    calc
      _ = ((i-p)^2+(j-r)^2)*second Z m - ((i-r)^2+(j-p)^2)*second Z m := by ring
      _ = 0 := a
  have b := (mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (mul_ne_zero (by decide) (sub_ne_zero.mpr ne)) (sub_ne_zero.mpr pr.symm))
  rw [(centered Z m size c).2.2] at b
  exact (mul_eq_zero.mp b).resolve_left (by decide)

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
