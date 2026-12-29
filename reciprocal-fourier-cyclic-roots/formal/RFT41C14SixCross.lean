module

public import RFT41C14SixOneOne

public section

/- The full coefficient parity of a signed four-wave expression. The carry at the constant slot
is fixed by augmentation. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

variable {ψ : ℂ}

theorem even_aug (hp : IsPrimitiveRoot ψ 7) (c : I → ℤ)
    (van : GloballyEven ψ (spec ψ c 1)) (aug : (∑ x, c x) = 0)
    (x : I) : (2 : ℤ) ∣ c x := by
  have all := (globally_even_iff hp c).mp van
  have sum (T : Finset I) : (2 : ℤ) ∣ ∑ j ∈ T, (c j - c 0) := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact dvd_zero _
    | @insert j T hj ih =>
      rw [Finset.sum_insert hj]
      exact dvd_add (all j) ih
  obtain ⟨v,hv⟩ := sum Finset.univ
  have card : Fintype.card I = 7 := ZMod.card 7
  rw [Finset.sum_sub_distrib,aug,Finset.sum_const,Finset.card_univ,card,
    nsmul_eq_mul] at hv
  have hv' : 0 - 7*c 0 = 2*v := by simpa only [Nat.cast_ofNat] using hv
  obtain ⟨u,hu⟩ := all x
  refine ⟨u-v-3*c 0,?_⟩
  linear_combination hu - hv'

/-- Indicator of a single prescribed residue. -/
@[expose] def keyPrice (a x : I) : ℤ := if x=a then 1 else 0

/-- Alternating combination of four residue indicators. -/
def fourPrice (a b c d x : I) :=
  (keyPrice a x - keyPrice b x) - (keyPrice c x - keyPrice d x)

theorem price_wave (ψ : ℂ) (a : I) : spec ψ (keyPrice a) 1 = wave ψ a := by
  unfold spec
  rw [Finset.sum_eq_single a]
  · simp [keyPrice]
  · intro x _ ne
    simp [keyPrice,ne]
  · simp

theorem price_four (ψ : ℂ) (a b c d : I) :
    spec ψ (fourPrice a b c d) 1 =
      wave ψ a - wave ψ b - (wave ψ c - wave ψ d) := by
  have e : spec ψ (fourPrice a b c d) 1 =
      spec ψ (keyPrice a) 1 - spec ψ (keyPrice b) 1 -
      (spec ψ (keyPrice c) 1 - spec ψ (keyPrice d) 1) := by
    simp only [spec,fourPrice,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  rw [e,price_wave,price_wave,price_wave,price_wave]

/-- The four within-side and within-cofactor inequalities are proved
    separately on the original labels. There is no independent choice of
    matching in the two residue fields. -/
theorem forced_cross (hp : IsPrimitiveRoot ψ 7) {a b c d : I}
    (ab : a ≠ b) (ad : a ≠ d) (cb : c ≠ b)
    (he : GloballyEven ψ (7 * (wave ψ a - wave ψ b - (wave ψ c - wave ψ d)))) :
    a=c ∧ b=d := by
  let p := fourPrice a b c d
  have aug : (∑ x, p x) = 0 := by
    simp [p,fourPrice,Finset.sum_sub_distrib,keyPrice]
  have h7 : GloballyEven ψ (7 * spec ψ p 1) := by
    unfold p
    rw [price_four]
    exact he
  obtain ⟨v,hv,eq⟩ := h7
  have three : InOrder ψ 3 := by simpa using integer_order ψ 3
  have ev : GloballyEven ψ (spec ψ p 1) :=
    ⟨v-3*spec ψ p 1,order_sub hp hv (three.mul (coeff_order ψ p) hp),
      by linear_combination eq⟩
  constructor
  · by_contra ac
    have bad := even_aug hp p ev aug a
    norm_num [p,fourPrice,keyPrice,ab,ac,ad] at bad
  · by_contra bd
    have bad := even_aug hp p ev aug b
    norm_num [p,fourPrice,keyPrice,ab.symm,cb.symm,bd] at bad

end RF.T41.Fourteen.Rows.Six
