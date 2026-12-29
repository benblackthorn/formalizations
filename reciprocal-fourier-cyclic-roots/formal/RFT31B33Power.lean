module

public import RFT31B33Labels

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- The same thirteenth-root substitution acts on S and on its *actual*
odd part. No invariance of either set under frequency multiplication. -/
theorem held33 {y z w t : ℂ} (hy : y^13=1) (h : Path31 z w y t)
    (ht : t=y ∨ t=y^3) (S : Mask) :
    Path31 z w (slope33 y S) (slope33 y S) := by
  have locked (U : Mask) : Path31 z w (slope30 y U) (slope30 y U) := by
    have e := slope_path30 h U
    have eq : slope30 t U = slope30 y U := by
      rcases ht with u|u
      · rw [u]
      · rw [u,cubic_slope30 hy]
    rw [eq] at e
    exact e
  have d := locked (shaded33 S)
  unfold slope33
  rw [two_mul]
  exact (locked S).sub (d.add d)

/-- The polynomial is C·(T²−1)+A·T. Its leading coefficient need
not be assumed nonzero. The two powers act on one common polynomial. -/
theorem slope_test33 {y v : ℂ} (hy : y^13=1) (nv : v ≠ 0)
    (tv : ∃ n : ℕ, 0 < n ∧ v^n=1) (S : Mask)
    {A : ℤ} (hA : (A : ℂ) ≠ 0) :
    (A : ℂ)+(v-v⁻¹)*slope33 y S ≠ 0 := by
  intro e
  let C := slope33 y S
  have base : root31 C (A : ℂ) (-C) v := by
    change (A : ℂ)+(v-v⁻¹)*C=0 at e
    unfold root31
    linear_combination v*e + C*mul_inv_cancel₀ nv
  have move {N a : ℕ} (hn : 0 < N) (cop : Nat.Coprime a N)
      (ey : y^N=1) (ev : v^N=1) (same : y^a=y ∨ y^a=y^3) :
      root31 C (A : ℂ) (-C) (v^a) := by
    unfold root31
    refine substitute31 hn cop ?_ base
    intro z w roots
    have c := held33 hy (roots y ey) same S
    have f := roots v ev
    exact ((c.mul (f.pow 2)).add ((Path31.int (z:=z) (w:=w) A).mul f)).add c.neg
  obtain ⟨n,hn,hv⟩ := actual_order31 tv
  have fixed : fixed31 n v := by
    refine ⟨C,(A : ℂ),-C,hA,base,?_⟩
    intro s hs unit
    have h39 : y^39=1 := by
      change y^(13*3)=1
      rw [pow_mul,hy,one_pow]
    refine move (Nat.mul_pos (by decide : 0 < 39) hn)
      ((next_unit31 hs).mul_right unit) ?_ ?_ (Or.inl ?_)
    · rw [pow_mul,h39,one_pow]
    · rw [Nat.mul_comm 39 n,pow_mul,hv.pow_eq_one,one_pow]
    · obtain ⟨i,hi⟩ := hs
      rw [hi,pow_add,pow_one,pow_mul,h39,one_pow,mul_one]
  have order : v^78=1 :=
    (hv.pow_eq_one_iff_dvd 78).mpr (fixed_divides31 hn hv fixed)
  have ey : y^78=1 := by
    change y^(13*6)=1
    rw [pow_mul,hy,one_pow]
  have cub : y^29=y^3 := by
    change y^(13*2+3)=y^3
    rw [pow_add,pow_mul,hy,one_pow,one_mul]
  exact no_pair30 nv order hA base
    (move (a:=29) (by decide : 0 < 78) (by decide) ey order (Or.inr cub))

end RFT31.OriginalSix.Pilot
