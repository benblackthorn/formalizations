module

public import ADRankProofs
public import ADBinary
public import ADSharp
import ADWalsh

/-! # Non-vacuity witnesses for `ADRankProofs`

Each theorem applies one `_verified` theorem of `ADRankProofs` through all binders of a clause
that carries hypotheses, at concrete small inputs.

* `parityRank_verified_input`: the ordinary integer dot product in dimension two is a lift of
  the binary inner product, so its rational rank is at least two.
* `sharp_verified_input`: dimension one, `h = 1`, Bernoulli laws of parameter `√(1/1)/4 = 1/4`,
  and the constant rectangle `{0} × 𝔽₂` with masses `3/4` and `1` at loss `L = 1`.
* `layer_verified_input`: the threshold `N` of the claim is not known, so the input is uniform
  in it: dimension `n = N + 9` (so the weight `⌊√n/3⌋` is positive), the full weight layer, and
  the constant rectangle of words supported on the first and on the last coordinates.
* `cosets_verified_input`: the sign pairing on `𝔽₂³`, the rectangle `{e₁, e₁ + e₂} × {e₁, e₁ + e₃}`
  of constant value `-1`, and the constant cosets `(e₁ + ⟨e₂⟩) × (e₁ + ⟨e₃⟩)`, whose directions
  `e₂` and `e₃` are orthogonal.
-/

public section

namespace ApproximateDuality.RankExamples

/-- Claim `parity-rank` at `n = 2`: the integer dot product of the `0/1` representatives lifts
the binary inner product, so its rational rank is at least two. -/
theorem parityRank_verified_input :
    2 ≤ (Matrix.map (fun x y : Fin 2 → ZMod 2 => ∑ i, ((x i).val : ℤ) * (y i).val :
      Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℤ) (fun a => (a : ℚ))).rank :=
  (Rank.parityRank_verified 2).2 (fun x y => ∑ i, ((x i).val : ℤ) * (y i).val)
    fun x y => intCast_sum_val_mul_val x y

/-- Claim `sharp` at `n = 1`, `h = 1`, with both laws Bernoulli of parameter `1/4`: the bias
identity and bound hold, and the constant rectangle `{0} × 𝔽₂`, of masses `3/4` and `1`, gives
`c ≤ 1` at loss `L = 1`. -/
theorem sharp_verified_input :
    let p := bernoulliLaw 1 (1 / 4) (by norm_num) (by norm_num)
    ∃ c : ℝ, 0 < c ∧
      ∑ x, ∑ y, p.mass x * p.mass y * (if dot x y = 0 then 1 else -1) =
          (1 - 2 * (Real.sqrt ((1 : ℝ) / (1 : ℕ)) / 4) ^ 2) ^ 1 ∧
        (2 : ℝ) ^ (-(1 : ℝ)) ≤ (1 - 2 * (Real.sqrt ((1 : ℝ) / (1 : ℕ)) / 4) ^ 2) ^ 1 ∧
        c * Real.sqrt (((1 : ℕ) : ℝ) * 1) ≤ 1 := by
  intro p
  obtain ⟨c, hc, h⟩ := Rank.sharp_verified
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have hp : ∀ x : Fin 1 → ZMod 2, p.mass x = ∏ i, if x i = 0
      then 1 - Real.sqrt ((1 : ℝ) / (1 : ℕ)) / 4 else Real.sqrt ((1 : ℝ) / (1 : ℕ)) / 4 :=
    fun x => by
      simp only [p, bernoulliLaw_mass, Nat.cast_one, div_one, Real.sqrt_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      rcases zmod_two_eq_zero_or_one (x i) with hx | hx <;> simp [hx, h1, bitMass_zero, bitMass_one]
  obtain ⟨hbias, hbound, hloss⟩ := h 1 1 le_rfl zero_le_one (by norm_num) p p hp hp
  refine ⟨c, hc, hbias, hbound, hloss {0} Finset.univ 1 ⟨0, fun x hx y _ => ?_⟩ ?_ ?_⟩
  · rw [Finset.mem_singleton.mp hx]
    simp [dot]
  · rw [Finset.sum_singleton, hp, Real.rpow_neg_one]
    norm_num
  · rw [p.total, Real.rpow_neg_one]
    norm_num

/-- Claim `layer`, uniformly in its unknown threshold `N`, in dimension `n = N + 9`: the layer
`S` of weight `⌊√n/3⌋` has bias at least `7/9`, and the constant rectangle `A × B` of words
supported on the first `n/2` and on the remaining coordinates keeps at most a `2^(1 - ⌊√n/3⌋)`
fraction of `S` on one side. -/
theorem layer_verified_input :
    ∃ N : ℕ, (
      let n := N + 9
      let S := layer n ⌊Real.sqrt n / 3⌋₊
      let A := Finset.univ.filter fun x : Fin n → ZMod 2 => ∀ i : Fin n, n / 2 ≤ (i : ℕ) → x i = 0
      let B := Finset.univ.filter fun y : Fin n → ZMod 2 => ∀ i : Fin n, (i : ℕ) < n / 2 → y i = 0
      (7 : ℝ) / 9 ≤
          |∑ x ∈ S, ∑ y ∈ S, (if dot x y = 0 then (1 : ℝ) else -1)| / (S.card * S.card) ∧
        (min (A ∩ S).card (B ∩ S).card : ℝ) / S.card ≤
          (2 : ℝ) ^ (1 - (⌊Real.sqrt n / 3⌋₊ : ℝ))) := by
  obtain ⟨N, hN⟩ := Rank.layer_verified
  refine ⟨N, ?_⟩
  intro n S A B
  have h := hN n (Nat.le_add_right N 9) S fun x => mem_layer x
  refine ⟨h.1, h.2 A B ⟨0, fun x hx y hy => ?_⟩⟩
  show ∑ i, x i * y i = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases le_or_gt (n / 2) (i : ℕ) with hi | hi
  · rw [(Finset.mem_filter.mp hx).2 i hi, zero_mul]
  · rw [(Finset.mem_filter.mp hy).2 i hi, mul_zero]

/-- Claim `cosets` for the sign pairing on `𝔽₂³`. The rectangle `{e₁, e₁ + e₂} × {e₁, e₁ + e₃}`
has constant value `-1` and extends to constant cosets. The cosets `e₁ + ⟨e₂⟩` (vectors vanishing
at coordinates `0, 2` after subtracting `e₁`) and `e₁ + ⟨e₃⟩` carry a constant pairing, so their
directions `e₂` and `e₃` are orthogonal. -/
theorem cosets_verified_input :
    (∃ H K : AddSubgroup (Fin 3 → ZMod 2),
      (∀ z ∈ ({![1, 0, 0], ![1, 1, 0]} : Set (Fin 3 → ZMod 2)), z - ![1, 0, 0] ∈ H) ∧
      (∀ w ∈ ({![1, 0, 0], ![1, 0, 1]} : Set (Fin 3 → ZMod 2)), w - ![1, 0, 0] ∈ K) ∧
      ∀ z w, z - ![1, 0, 0] ∈ H → w - ![1, 0, 0] ∈ K →
        signPairing 3 z w = signPairing 3 ![1, 0, 0] ![1, 0, 0]) ∧
    signPairing 3 ![0, 1, 0] ![0, 0, 1] = 1 := by
  have h := Rank.cosets_verified (Fin 3 → ZMod 2) (Fin 3 → ZMod 2) (signPairing 3)
    (perfect_signPairing 3)
  refine ⟨h.1 {![1, 0, 0], ![1, 1, 0]} {![1, 0, 0], ![1, 0, 1]} ![1, 0, 0] ![1, 0, 0]
    (Set.mem_insert _ _) (Set.mem_insert _ _) ?_,
    h.2 (AddSubgroup.pi {0, 2} fun _ => ⊥) (AddSubgroup.pi {0, 1} fun _ => ⊥) ![1, 0, 0]
      ![1, 0, 0] ?_ ![0, 1, 0] ?_ ![0, 0, 1] ?_⟩
  · rintro z (rfl | rfl) w (rfl | rfl) <;>
      exact congrArg binarySign (by simp [dot, Fin.sum_univ_three])
  · intro z w hz hw
    have hz0 := (AddSubgroup.mem_pi _).mp hz 0 (by simp)
    have hz2 := (AddSubgroup.mem_pi _).mp hz 2 (by simp)
    have hw0 := (AddSubgroup.mem_pi _).mp hw 0 (by simp)
    have hw1 := (AddSubgroup.mem_pi _).mp hw 1 (by simp)
    simp only [AddSubgroup.mem_bot, Pi.sub_apply, sub_eq_zero] at hz0 hz2 hw0 hw1
    exact congrArg binarySign (by simp [dot, Fin.sum_univ_three, hz0, hz2, hw0, hw1])
  · exact (AddSubgroup.mem_pi _).mpr fun i hi => by rcases hi with rfl | rfl <;> simp
  · exact (AddSubgroup.mem_pi _).mpr fun i hi => by rcases hi with rfl | rfl <;> simp

end ApproximateDuality.RankExamples
