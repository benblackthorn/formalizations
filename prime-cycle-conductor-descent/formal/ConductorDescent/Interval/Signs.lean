module

public import ConductorDescent.Statements.Families
import ConductorDescent.Interval.Parameters
import ConductorDescent.Boundary.Roots

/-!
# The two descriptions at a fixed start

Negating both rows of heights reverses the parametrization. Conversely, if
the images agree, a pair of sites one step apart in the second description
recovers its parameter as a fixed integer power of the first. Exchanging
the descriptions shows that the exponent is a unit.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {p : ℕ} {G : Type u} {P : OrderedRows G} {U V : SiteHeights G}

private theorem option_neg {I : Type*} (v : I → ℤ) (i : Option I) :
    i.elim 0 (-v) = -(i.elim 0 v) := by
  cases i <;> simp

theorem negative_row {W : G → ℂ} {u : G → ℤ} {a : Fin 3 → ℤ}
    (h : CycleHeights p W u a) : CycleHeights p W (-u) (-a) := by
  obtain ⟨e, mark, he⟩ := h
  refine ⟨e, mark, fun i w => ⟨(he i w).1, ?_⟩⟩
  rw [option_neg, option_neg, (he i w).2]

private theorem negative_match {a x : Fin 3 → ℤ} (h : MatchesTriple a x) :
    MatchesTriple (-a) x := by
  rcases h with ⟨σ, rfl | rfl⟩
  · exact ⟨σ, Or.inr rfl⟩
  · exact ⟨σ, Or.inl (neg_neg _)⟩

private theorem negative_pattern {a b : Fin 3 → ℤ} (h : HeightPattern a b) :
    HeightPattern (-a) (-b) :=
  ⟨negative_match h.1, negative_match h.2⟩

private theorem negative_count [Group G] [Fintype G] (P : OrderedRows G) (U : SiteHeights G)
    (t : G) (d : ℤ) (w : ℂ) :
    heightCount P (-U) t d w = heightCount P U t (-d) w := by
  have eq (i : Option G ⊕ Option G) :
      heightDifference (-U) t i = -heightDifference U t i := by
    rcases i with (_ | x) | (_ | x) <;> simp [heightDifference] <;> omega
  simp only [heightCount, eq, neg_eq_iff_eq_neg]

theorem negative_circle (P : OrderedRows G) (U : SiteHeights G) :
    circle P (-U) = circle P U := by
  have eq (z : ℂ) : rephase P (-U) z = rephase P U z⁻¹ := by
    simp only [rephase, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, inv_zpow, zpow_neg]
  ext Q
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z⁻¹, by change ‖z⁻¹‖ = 1; rw [norm_inv, show ‖z‖ = 1 from hz, inv_one], (eq z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z⁻¹, by change ‖z⁻¹‖ = 1; rw [norm_inv, show ‖z‖ = 1 from hz, inv_one],
      by rw [eq, inv_inv]⟩

/-- Equality of all unit-circle characters forces equality of the exponents.
Test against a root of order one more than the absolute difference. -/
private theorem exponent_unique {j k : ℤ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → z ^ j = z ^ k) : j = k := by
  let n := (j - k).natAbs + 1
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  have hr := root_primitive n hn
  have hz : ‖root n‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hr.pow_eq_one hn
  have eq : root n ^ (j - k) = 1 := by
    rw [zpow_sub₀ (unit_ne_zero hz), h _ hz, div_self (zpow_ne_zero _ (unit_ne_zero hz))]
  have dv : n ∣ (j - k).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr ((hr.zpow_eq_one_iff_dvd _).mp eq)
  by_contra ne
  have pos : 0 < (j - k).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)
  exact (Nat.not_succ_le_self _) (Nat.le_of_dvd pos dv)

/-- The parameter in the second description is a power of the first. -/
private theorem scale_exponents (hp : p ≠ 0) (ha : IsRow p P.1) (hb : IsRow p P.2)
    (sv : UnitStep P.1 V.1) (eq : circle P U = circle P V) :
    ∃ d : ℤ, (∀ x, U.1 x = d * V.1 x) ∧ (∀ x, U.2 x = d * V.2 x) := by
  obtain ⟨x, y, colour, step⟩ := sv
  let d := U.1 x - U.1 y
  have act (z : ℂ) (hz : ‖z‖ = 1) : rephase P U z = rephase P V (z ^ d) := by
    have mem : rephase P U z ∈ circle P V := eq ▸ Set.mem_image_of_mem _ hz
    obtain ⟨w, hw, he⟩ := mem
    have ratio := congrArg (fun Q : OrderedRows G => Q.1 x / Q.1 y) he
    change P.1 x * w ^ V.1 x / (P.1 y * w ^ V.1 y) =
      P.1 x * z ^ U.1 x / (P.1 y * z ^ U.1 y) at ratio
    have nz := letter_ne_zero hp (ha y)
    rw [colour, mul_div_mul_left _ _ nz, mul_div_mul_left _ _ nz, ← zpow_sub₀ (unit_ne_zero hw),
      ← zpow_sub₀ (unit_ne_zero hz), step, zpow_one] at ratio
    exact he.symm.trans (congrArg (rephase P V) ratio)
  refine ⟨d, fun i => exponent_unique fun z hz => ?_, fun i => exponent_unique fun z hz => ?_⟩
  · rw [zpow_mul]
    exact mul_left_cancel₀ (letter_ne_zero hp (ha i))
      (congrArg (fun Q : OrderedRows G => Q.1 i) (act z hz))
  · rw [zpow_mul]
    exact mul_left_cancel₀ (letter_ne_zero hp (hb i))
      (congrArg (fun Q : OrderedRows G => Q.2 i) (act z hz))

variable [Group G] [Fintype G]

private theorem negative_assignment (h : (P, U) ∈ successfulAssignments p G) :
    (P, -U) ∈ successfulAssignments p G := by
  obtain ⟨a, b, ha, hb, pat⟩ := h.2.1
  refine ⟨h.1, ⟨-a, -b, negative_row ha, negative_row hb, negative_pattern pat⟩, ?_⟩
  intro t ht d w hw v hv
  rw [negative_count, negative_count]
  exact h.2.2 t ht (-d) w hw v hv

/-- Exactly the two simultaneous signs give this image at this starting pair. -/
theorem signed_descriptions (pp : p.Prime) (h : (P, U) ∈ successfulAssignments p G) :
    U ≠ -U ∧
    {V : SiteHeights G | (P, V) ∈ successfulAssignments p G ∧ circle P V = circle P U} =
      {U, -U} := by
  obtain ⟨x, y, _, step⟩ := (assignment_steps pp.one_lt h).1
  constructor
  · intro eq
    have ex : U.1 x = -U.1 x := congrArg (fun T : SiteHeights G => T.1 x) eq
    have ey : U.1 y = -U.1 y := congrArg (fun T : SiteHeights G => T.1 y) eq
    omega
  ext V
  constructor
  · rintro ⟨hv, eq⟩
    obtain ⟨d, a, b⟩ := scale_exponents pp.ne_zero h.1.1.1 h.1.1.2.1
      (assignment_steps pp.one_lt hv).1 eq.symm
    have unit : d * (V.1 x - V.1 y) = 1 := by rw [mul_sub, ← a, ← a, step]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one unit with rfl | rfl
    · exact Or.inl (Prod.ext (funext fun i => by simpa using (a i).symm)
        (funext fun i => by simpa using (b i).symm))
    · exact Or.inr (Prod.ext (funext fun i => by simp [a])
        (funext fun i => by simp [b]))
  · rintro (rfl | e)
    · exact ⟨h, rfl⟩
    · change V = -U at e
      subst V
      exact ⟨negative_assignment h, negative_circle P U⟩

end ConductorDescent.Interval
