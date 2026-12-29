module

public import Cyc22FixtureMomentColumns

public section

/- Inverse Fourier readback, normalized after translating the singleton
row to zero and two missing column keys to +1 and -1. W is inverse
frequency, so the forward exponent is negative in W. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment

variable {K : Type} [Field K] [CharZero K] {W : K}

/-- Fourier sum over the eleven residues using a negative exponent. -/
@[expose] def forward (W : K) (a : F → K) (j : F) : K :=
  ∑ i : F, a i * wave W (-(i*j))

/-- Point mass of the prescribed amplitude at a single frequency. -/
@[expose] def point (k : F) (A : K) (j : F) : K := if j=k then A else 0
/-- Sign positive on the selected set and negative outside it. -/
@[expose] def signedBit (N : Finset F) (j : F) : K := (if j ∈ N then 2 else 0) - 1

omit [CharZero K] in
theorem orthogonal (hw : IsPrimitiveRoot W 11) (u : F) :
    (∑ j : F, wave W (u*j)) = 11 * (spike u : K) := by
  by_cases hu : u=0
  · subst u
    have size : Fintype.card F=11 := by decide
    simp [spike,wave_zero,size,nsmul_eq_mul]
  have ne : wave W u ≠ 1 := by
    intro e
    have bound : ∀ x : F, x.val < 11 := by decide
    have eq := hw.pow_inj (bound u) (by decide : 0<11)
      (show W^u.val = W^0 by rw [pow_zero]; exact e)
    exact hu ((by decide : ∀ x : F, x.val=0 → x=0) u eq)
  let g := fun j : F => wave W (u*j)
  have h : (∑ j, g j)*wave W u = (∑ j, g j) := by
    calc
      _ = ∑ j, g ((Equiv.addRight (1:F)) j) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        change wave W (u*j)*wave W u = wave W (u*(j+1))
        rw [mul_add,mul_one,wave_add hw]
      _ = _ := Equiv.sum_comp (Equiv.addRight (1:F)) g
  have z : (∑ j, g j)*(wave W u-1) = 0 := by rw [mul_sub,h,mul_one,sub_self]
  have s : (∑ j, g j) = 0 := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne)
  simpa only [spike,ite_eq_right hu,Int.cast_zero,mul_zero,g] using s

omit [CharZero K] in
theorem inversion (hw : IsPrimitiveRoot W 11) (a : F → K) (t : F) :
    (∑ j : F, wave W (t*j)*forward W a j) = 11*a t := by
  have prod (i j : F) :
      wave W (t*j)*(a i*wave W (-(i*j))) = a i*wave W ((t-i)*j) := by
    rw [sub_mul,sub_eq_add_neg,wave_add hw]
    ring
  unfold forward
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [prod,← Finset.mul_sum,orthogonal hw]
  rw [Finset.sum_eq_single t]
  · simp [spike,mul_comm]
  · intro i _ hi
    simp [spike,sub_ne_zero.mpr hi.symm]
  · intro h
    exact (h (Finset.mem_univ t)).elim

omit [CharZero K] in
private theorem single_wave (W : K) (k t : F) (A : K) :
    (∑ j : F, wave W (t*j)*point k A j) = A*wave W (t*k) := by
  rw [Finset.sum_eq_single k]
  · simp [point,mul_comm]
  · intro j _ ne
    simp [point,ne]
  · intro h
    exact (h (Finset.mem_univ k)).elim

omit [CharZero K] in
theorem missing_wave (W : K) (n t : F) :
    (∑ j : F, wave W (t*j)*point n 1 j) = wave W (t*n) := by
  rw [single_wave,one_mul]

omit [CharZero K] in
theorem signed_wave (hw : IsPrimitiveRoot W 11) (N : Finset F) (t : F) :
    (∑ j : F, wave W (t*j)*signedBit N j) = response W N t := by
  have mass : (∑ j : F, wave W (t*j)*(if j ∈ N then 2 else 0)) =
      (∑ j ∈ N, wave W (t*j))*2 := by
    simp only [mul_ite,mul_zero]
    rw [← Finset.sum_filter]
    have eq : (Finset.univ.filter fun j : F => j ∈ N) = N := by ext j; simp
    rw [eq, Finset.sum_mul]
  simp only [signedBit,mul_sub,mul_one,Finset.sum_sub_distrib]
  rw [mass,orthogonal hw,response,mul_comm _ (2:K)]

/-- Invert one spectral packet. The three original coefficients
are forced to vanish, and then all majority amplitudes vanish. -/
theorem packet_zero (hw : IsPrimitiveRoot W 11) {x y z : F}
    {a : F → K} (hx : a x=0) (hy : a y=0) (hz : a z=0)
    (A B C : K) (tail g : F → K)
    (shape : ∀ j, forward W a j = point 1 A j + point (-1) B j + C*tail j)
    (read : ∀ t, (∑ j : F, wave W (t*j)*tail j) = g t)
    (hd : det3 W g x y z ≠ 0) : C=0 ∧ ∀ t, a t=0 := by
  have identity (t : F) : row W g A B C t = 11*a t := by
    have h := inversion hw a t
    have last (j : F) :
        wave W (t*j)*(C*tail j) = C*(wave W (t*j)*tail j) := by ring
    simp only [shape,mul_add,Finset.sum_add_distrib,last] at h
    rw [single_wave,single_wave,← Finset.mul_sum,read t,mul_one,mul_neg_one] at h
    exact h
  obtain ⟨ha,hb,hc⟩ := kernel_zero hd A B C
    (by rw [identity,hx,mul_zero]) (by rw [identity,hy,mul_zero])
    (by rw [identity,hz,mul_zero])
  refine ⟨hc,fun t => ?_⟩
  have zt : 11*a t=0 := by rw [← identity,row,ha,hb,hc]; ring
  exact (mul_eq_zero.mp zt).resolve_left (by norm_num)

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
