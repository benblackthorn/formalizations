module

public import ApproximateDuality
import ADSets
import ADFixed

/-! # Proofs: points, sets and matching families

Each statement of `ApproximateDuality` is proved by a theorem whose type is exactly that
statement.

* `points_verified`: a most likely point beats the average point (`exists_inv_card_le_mass`),
  which has mass `2^(-n)` in `F₂ⁿ` (`bits_card_binary`); for `h ≥ n` the point rectangle
  `rectangle_binary_points` is within loss `√(nh)` (`rectangle_mono`). At bias one,
  `rectangle_binary_perfect_bias` gives cosets of full mass with constant inner product; they
  contain both supports (`sub_mem_of_one_le_cosetMass`).
* `sets_verified`: `sets_of_binary` passes to uniform laws on the two sets and covers `h > n`
  with the point bound; `binary_holds` supplies the binary estimate from `duality_holds`.
* `trivialMatching_verified`: `matching_bits_le`, and the matching condition separates left
  vectors.
* `matchingCrossover_verified`: `matching_crossover` at the real casts of `m` and `d`.
* `fixed_verified`: `matching_empty`, `matching_fixed` and `matching_moving`, all derived from
  the matching estimate `matching_holds`. -/

public section
noncomputable section

namespace ApproximateDuality.Families

/-! ## Points -/

open Classical in
/-- A coset carrying mass at least one contains every point of positive mass. -/
theorem sub_mem_of_one_le_cosetMass {G : Type} [Fintype G] [AddCommGroup G] (p : Law G)
    (H : AddSubgroup G) (x₀ x : G) (h1 : 1 ≤ cosetMass p H x₀) (hx : 0 < p.mass x) :
    x - x₀ ∈ H := by
  by_contra hn
  have hle : cosetMass p H x₀ ≤ 1 - p.mass x := by
    unfold cosetMass
    calc (∑ z, if z - x₀ ∈ H then p.mass z else 0)
        ≤ ∑ z, (p.mass z - if z = x then p.mass x else 0) :=
          Finset.sum_le_sum fun z _ => by
            by_cases hz : z = x
            · subst hz
              simp [hn]
            · rw [ite_eq_right hz, sub_zero]
              split_ifs
              · exact le_rfl
              · exact p.nonneg z
      _ = 1 - p.mass x := by
          rw [Finset.sum_sub_distrib, p.total]
          simp
  linarith

/-- **Claim `points`.** Most likely points cost at most `n` bits, which is within `√(nh)` for
`h ≥ n`, and at bias one the full supports lose nothing. -/
theorem points_verified : points := by
  intro n p r
  refine ⟨⟨Finite.exists_max p.mass, Finite.exists_max r.mass, fun x y hx hy => ?_,
    fun h hnh => ?_⟩, fun hbias => ?_⟩
  · obtain ⟨x₀, hx₀⟩ := exists_inv_card_le_mass p
    obtain ⟨y₀, hy₀⟩ := exists_inv_card_le_mass r
    rw [← bits_card_binary n, two_rpow_neg_bits (by exact_mod_cast Fintype.card_pos)]
    exact ⟨hx₀.trans (hx x₀), hy₀.trans (hy y₀)⟩
  · refine rectangle_mono ?_ (rectangle_binary_points p r dot)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [Real.le_sqrt hn0 (by nlinarith)]
    nlinarith
  · have hrect := rectangle_binary_perfect_bias p r hbias
    refine ⟨?_, hrect⟩
    obtain ⟨H, K, x₀, y₀, hp, hr, hc⟩ := hrect
    rw [neg_zero, Real.rpow_zero] at hp hr
    exact ⟨dot x₀ y₀, fun x y hx hy => hc x y (sub_mem_of_one_le_cosetMass p H x₀ x hp hx)
      (sub_mem_of_one_le_cosetMass r K y₀ y hr hy)⟩

/-! ## Sets -/

/-- **Claim `sets`.** The set form of the binary estimate at every bias, from uniform laws on
the two sets. -/
theorem sets_verified : sets := sets_of_binary binary_holds

/-! ## Matching families -/

/-- **Claim `trivial-matching`.** Left vectors are distinct, so `log N ≤ d log m`. -/
theorem trivialMatching_verified : trivialMatching := by
  intro m d N hm hN u v huv
  have : NeZero m := ⟨by omega⟩
  refine ⟨fun i j h => (huv i j).1 ?_, matching_bits_le u v huv hN⟩
  rw [h]
  exact (huv j j).2 rfl

/-- **Claim `matching-crossover`.** Above `m^(2C) / (log m)²` the bound `m^C √d` is below
`d log m`. -/
theorem matchingCrossover_verified : matchingCrossover :=
  fun _ _ _ hm hcut => matching_crossover (by exact_mod_cast hm) hcut

/-- **Claim `fixed`.** The empty list, the bound `O_m(√d)` at fixed modulus and the bound
`d^(1/2 + o(1))` for `m = d^o(1)`. -/
theorem fixed_verified : fixed :=
  ⟨matching_empty, ⟨matching_fixed, matching_moving⟩⟩

end ApproximateDuality.Families
