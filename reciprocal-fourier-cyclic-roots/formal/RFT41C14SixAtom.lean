module

public import RFT41C14SixLayer

public section

/- Labelled long-line generator for the single missing input h and two target omissions i,j. All
transforms use +xt. The atom's input exponent therefore has the sign (h-x)i. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {P M : Finset I} {h i j n : I}

/-- Difference of two waves on the displacement from the chosen centre. -/
@[expose] def atom (ψ : ℂ) (h i j x : I) : ℂ :=
  wave ψ ((h-x)*i) - wave ψ ((h-x)*j)

/-- Exponent combining a displacement term with a frequency term. -/
@[expose] def exponentAt (h i n x : I) := (h-x)*i + x*n

/-- Partial wave sum for the affine exponent. -/
@[expose] def packet (ψ : ℂ) (P : Finset I) (h i n : I) : ℂ :=
  ∑ x ∈ P, wave ψ (exponentAt h i n x)

theorem atom_sum (hp : IsPrimitiveRoot ψ 7) (P : Finset I) (h i j n : I) :
    rowSum ψ P (atom ψ h i j) n = packet ψ P h i n - packet ψ P h j n := by
  simp only [rowSum,atom,packet,exponentAt,sub_mul,join hp,Finset.sum_sub_distrib]

theorem atom_ne (hp : IsPrimitiveRoot ψ 7) (ij : i ≠ j) {x : I} (xh : x ≠ h) :
    atom ψ h i j x ≠ 0 := by
  apply sub_ne_zero.mpr
  apply distinct hp
  exact fun e => ij (mul_left_cancel₀ (sub_ne_zero.mpr xh.symm) e)

theorem exp_inj (h : I) (ni : n ≠ i) : Function.Injective (exponentAt h i n) := by
  intro x y e
  apply mul_right_cancel₀ (sub_ne_zero.mpr ni)
  unfold exponentAt at e
  linear_combination e

theorem exp_const (h i x : I) : exponentAt h i i x = h*i := by
  unfold exponentAt
  ring

theorem packet_image (ψ : ℂ) (P : Finset I) (h : I) (ni : n ≠ i) :
    packet ψ P h i n = ∑ z ∈ P.image (exponentAt h i n), wave ψ z := by
  unfold packet
  symm
  exact Finset.sum_image (fun _ _ _ _ e => exp_inj h ni e)

theorem all_image (hole : ∀ x, x ∈ P ↔ x ≠ h) (ni : n ≠ i) :
    P.image (exponentAt h i n) = Finset.univ.erase (h*n) := by
  have atH : exponentAt h i n h = h*n := by simp [exponentAt]
  have inj := exp_inj h ni
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_erase.mpr ⟨fun e => (hole x).mp hx (inj (e.trans atH.symm)),
      Finset.mem_univ _⟩
  · intro hy
    obtain ⟨x,rfl⟩ := Finite.surjective_of_injective inj y
    refine Finset.mem_image.mpr ⟨x,(hole x).mpr ?_,rfl⟩
    intro e
    exact (Finset.mem_erase.mp hy).1 ((congrArg (exponentAt h i n) e).trans atH)

theorem atom_long (hp : IsPrimitiveRoot ψ 7)
    (hole : ∀ x, x ∈ P ↔ x ≠ h) (missing : ∀ t, t ∈ M ↔ t ≠ i ∧ t ≠ j) :
    ∀ t ∈ M, rowSum ψ P (atom ψ h i j) t = 0 := by
  intro t ht
  obtain ⟨ti,tj⟩ := (missing t).mp ht
  rw [atom_sum hp,packet_image ψ P h ti,packet_image ψ P h tj,
    all_image hole ti,all_image hole tj,sub_self]

end RF.T41.Fourteen.Rows.Six
