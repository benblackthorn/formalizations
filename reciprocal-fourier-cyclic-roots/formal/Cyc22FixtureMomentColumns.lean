module

public import Cyc22FixtureMomentTiny

public section

/- The three inverse-system columns, in the original sign convention.
W is the inverse of the forward 11th root after affine normalization. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment

variable {K : Type} [Field K] [CharZero K] {W : K} {x y z : F}

/-- Unit pulse at zero in the moment calculation. -/
@[expose] def spike (t : F) : ℤ := if t=0 then 1 else 0

/-- Twice the key wave sum corrected by eleven at zero. -/
@[expose] def response (W : K) (N : Finset F) (t : F) : K :=
  2*(∑ n ∈ N, wave W (t*n)) - 11*(spike t : K)

/-- Alternating product of waves at two sites and their negatives. -/
def wedge (W : K) (x y : F) : K :=
  wave W x * wave W (-y) - wave W (-x) * wave W y

/-- Cyclic expansion of a determinant using the alternating wave products. -/
def det3 (W : K) (g : F → K) (x y z : F) : K :=
  wedge W x y*g z + wedge W y z*g x + wedge W z x*g y

omit [CharZero K] in
theorem wave_add (hw : IsPrimitiveRoot W 11) (x y : F) :
    wave W (x+y) = wave W x * wave W y := by
  have period (u : ℕ) : W^(u%11) = W^u := by
    calc
      _ = W^(u%11)*W^(11*(u/11)) := by rw [pow_mul,hw.pow_eq_one,one_pow,mul_one]
      _ = _ := by rw [← pow_add,Nat.mod_add_div]
  unfold wave
  rw [ZMod.val_add,period,pow_add]

omit [CharZero K] in
theorem wave_zero (W : K) : wave W 0 = 1 := by
  rw [wave, show (0:F).val=0 by decide, pow_zero]

omit [CharZero K] in
private theorem mixed (hw : IsPrimitiveRoot W 11) (x y z n : F) :
    pair (wave W) x y z n = wedge W x y * wave W (z*n) := by
  have t : wedge W x y = wave W (x-y) - wave W (y-x) := by
    unfold wedge
    rw [← wave_add hw, ← wave_add hw, show x + -y = x-y by ring,
        show -x+y = y-x by ring]
  unfold pair
  rw [t,sub_mul,← wave_add hw,← wave_add hw]

omit [CharZero K] in
theorem disjoint_formula (hw : IsPrimitiveRoot W 11) (N : Finset F) (x y z : F) :
    det3 W (response W N) x y z = folded (wave W) spike N x y z := by
  unfold folded cycleSum
  simp only [mixed hw,mul_zero,wave_zero,mul_one,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  unfold det3 response
  ring

theorem disjoint_det (hw : IsPrimitiveRoot W 11) {N : Finset F}
    (away : Outside N) (size : N.card=2 ∨ N.card=3)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    det3 W (response W N) x y z ≠ 0 := by
  rw [disjoint_formula hw]
  exact no_small hw spike away size xy xz yz

theorem shared_det (hw : IsPrimitiveRoot W 11) {n : F} (away : Apart n)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    det3 W (fun t => wave W (t*n)) x y z ≠ 0 := by
  have h := pure_three hw away xy xz yz
  simpa only [cycleSum,mixed hw,det3] using h

/-- Combination of the two opposite waves and the response function. -/
@[expose] def row (W : K) (g : F → K) (A B C : K) (t : F) : K :=
  A*wave W t + B*wave W (-t) + C*g t

omit [CharZero K] in
/-- Explicit three-column elimination; no full-rank hypothesis enters. -/
theorem kernel_zero {g : F → K} (hd : det3 W g x y z ≠ 0) (A B C : K)
    (hx : row W g A B C x = 0) (hy : row W g A B C y = 0)
    (hz : row W g A B C z = 0) : A=0 ∧ B=0 ∧ C=0 := by
  let r := row W g A B C
  have step (u v : F → K) :
      r x*(u y*v z-u z*v y) + r y*(u z*v x-u x*v z) + r z*(u x*v y-u y*v x) = 0 := by
    unfold r
    rw [hx,hy,hz]
    ring
  have part (t : K) (u v : F → K)
      (formula : t * det3 W g x y z =
        r x*(u y*v z-u z*v y) + r y*(u z*v x-u x*v z) + r z*(u x*v y-u y*v x)) :
      t=0 := (mul_eq_zero.mp (formula.trans (step u v))).resolve_right hd
  refine ⟨part A (fun i => wave W (-i)) g ?_,part B g (wave W) ?_,
    part C (wave W) (fun i => wave W (-i)) ?_⟩ <;>
    unfold r row det3 wedge <;> ring

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
