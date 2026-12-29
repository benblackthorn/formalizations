module

public import RFT41C14SixPrice

public section

/- No short key may be omitted by the long target layer. At a retained key the two IMAGE SETS,
not only their values after evaluating a character, must coincide. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {P M Y : Finset I} {h i j n : I}

/-- At the first omission the left coefficient at a nonconstant exponent
    is −1, whereas any doubled right coefficient is even. -/
theorem first_impossible (hp : IsPrimitiveRoot ψ 7) (ij : i ≠ j)
    {x : I} (hx : x ∈ P) (xh : x ≠ h) :
    rowSum ψ P (atom ψ h i j) i ≠ 2 * rowSum ψ Y (atom ψ h i j) i := by
  intro test
  let z := exponentAt h j i x
  have nz : z ≠ h*i := by
    have atH : exponentAt h j i h = h*i := by simp [exponentAt]
    exact fun e => xh (exp_inj h ij (e.trans atH.symm))
  have c : ticket P (exponentAt h i i) z = 0 := by
    unfold ticket
    apply Finset.sum_eq_zero
    intro y _
    exact ite_eq_right (by rw [exp_const]; exact nz.symm)
  have v : z ∈ P.image (exponentAt h j i) := Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have e := short_price hp test z
  change ticket P (exponentAt h i i) z - ticket P (exponentAt h j i) z =
    2 * diff Y h i j i z at e
  rw [c,ticket_inj P (exp_inj h ij),ite_eq_left v,zero_sub] at e
  have d : (2 : ℤ) ∣ -1 := ⟨_,e⟩
  norm_num at d

theorem nonmissing (hp : IsPrimitiveRoot ψ 7) (ij : i ≠ j)
    {x : I} (hx : x ∈ P) (xh : x ≠ h)
    (test : rowSum ψ P (atom ψ h i j) n = 2 * rowSum ψ Y (atom ψ h i j) n) :
    n ≠ i ∧ n ≠ j := by
  constructor
  · intro eq
    subst n
    exact first_impossible hp ij hx xh test
  · intro eq
    subst n
    apply first_impossible (Y := Y) hp ij.symm hx xh
    rw [atom_sum hp,atom_sum hp] at test ⊢
    linear_combination -test

/-- Membership in the frequency set together with equality of the two exponent images. -/
@[expose] def matched (M Y : Finset I) (h i j n : I) : Prop :=
  n ∈ M ∧ Y.image (exponentAt h i n) = Y.image (exponentAt h j n)

theorem one_mark (hp : IsPrimitiveRoot ψ 7) (ij : i ≠ j)
    (hole : ∀ x, x ∈ P ↔ x ≠ h) (missing : ∀ t, t ∈ M ↔ t ≠ i ∧ t ≠ j)
    (live : P.Nonempty) (n : I) :
    rowSum ψ P (atom ψ h i j) n = 2 * rowSum ψ Y (atom ψ h i j) n ↔
      matched M Y h i j n := by
  constructor
  · intro test
    obtain ⟨x,hx⟩ := live
    obtain ⟨ni,nj⟩ := nonmissing hp ij hx ((hole x).mp hx) test
    have mem := (missing n).mpr ⟨ni,nj⟩
    refine ⟨mem,?_⟩
    rw [atom_long hp hole missing n mem] at test
    have zero : rowSum ψ Y (atom ψ h i j) n = 0 :=
      (mul_eq_zero.mp test.symm).resolve_left (by norm_num)
    have ker := spec_one_aug_zero ψ hp (diff Y h i j n)
      ((diff_wave hp Y h i j n).trans zero) (diff_mass Y h i j n)
    ext z
    have e := ker z
    rw [diff,ticket_inj Y (exp_inj h ni),ticket_inj Y (exp_inj h nj)] at e
    by_cases a : z ∈ Y.image (exponentAt h i n) <;>
      by_cases b : z ∈ Y.image (exponentAt h j n) <;> simp [a,b] at e ⊢
  · rintro ⟨mem,same⟩
    obtain ⟨ni,nj⟩ := (missing n).mp mem
    rw [atom_long hp hole missing n mem,atom_sum hp,
      packet_image ψ Y h ni,packet_image ψ Y h nj,same,sub_self,mul_zero]

end RF.T41.Fourteen.Rows.Six
