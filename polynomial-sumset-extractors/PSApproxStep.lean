module

public import PSApproxData

/-! Mask costs on parallel slices of a binary cube. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {a m : ℕ}

private theorem slice_union (T : (V a × V m) ≃ₗ[F] V (a + m))
    (E : V a → Finset (V m)) (b : V a → ℝ)
    (hE : ∀ x, ((E x).card : ℝ) / 2 ^ m ≤ b x) :
    ∃ S : Finset (V (a + m)), (S.card : ℝ) / 2 ^ (a + m) ≤ uniformMean b ∧
      ∀ x w, w ∈ E x → T (x, w) ∈ S := by
  let slice (x : V a) := (E x).image fun w => T (x, w)
  refine ⟨Finset.univ.biUnion slice, ?_, fun x w hw => ?_⟩
  · have hcard : (Finset.univ.biUnion slice).card ≤ ∑ x, (E x).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
    rw [uniformMean, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, pow_add, mul_comm, ← div_div]
    apply div_le_div_of_nonneg_right _ (pow_nonneg zero_le_two _)
    apply (div_le_iff₀ (pow_pos zero_lt_two m)).mpr
    refine (Nat.cast_le.mpr hcard).trans ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ => (div_le_iff₀ (pow_pos zero_lt_two m)).mp (hE x)
  · exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩

private theorem prefix_size (a m : ℕ) :
    2 ^ a - 1 + 2 ^ a * (2 ^ m - 1) < 2 ^ (a + m) := by
  rw [pow_add, Nat.mul_sub, Nat.mul_one]
  have ha : 0 < 2 ^ a := Nat.pow_pos (by decide)
  have hle : 2 ^ a ≤ 2 ^ a * 2 ^ m := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  omega

/-- In fixed coordinates, read the first block and use a separate mask program
on each parallel slice. -/
private theorem fixed_split_cost (graft : WeakPrefixGraft) {B : (V m → F) → ℝ}
    (hB : MaskCost m B) (T : (V a × V m) ≃ₗ[F] V (a + m)) :
    MaskCost (a + m) (fun g => uniformMean fun x => B (fun w => g (T (x, w)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    let b (x : V a) := B (fun w => g (T (x, w)))
    have hb (x : V a) : 0 ≤ b x ∧ b x ≤ 1 := hB.1 _
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun x _ => (hb x).1) (Nat.cast_nonneg _)
    · apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      simpa [nsmul_eq_mul] using
        Finset.sum_le_card_nsmul Finset.univ b 1 (fun x _ => (hb x).2)
  · intro g c
    apply congrArg uniformMean
    funext x
    exact hB.2.1 (fun w => g (T (x, w))) c
  intro g n U W L lift
  let coords := T.symm.toLinearMap.toAffineMap.comp W
  let X : V n →ᵃ[F] V a := AffineMap.fst.comp coords
  let Y : V n →ᵃ[F] V m := AffineMap.snd.comp coords
  have hcoords (z : V n) : T (X z, Y z) = W z := T.apply_symm_apply (W z)
  have hlift (x : V a) (w : V m) :
      ∃ z ∈ U, X.linear z = x ∧ Y.linear z = w ∧ L.linear z = 0 := by
    obtain ⟨z, hz, hW, hL⟩ := lift (T (x, w))
    have hp : T.symm (W.linear z) = (x, w) := by rw [hW, T.symm_apply_apply]
    exact ⟨z, hz, congrArg Prod.fst hp, congrArg Prod.snd hp, hL⟩
  have hX (x : V a) : ∃ z ∈ U, X.linear z = x := by
    obtain ⟨z, hz, hx, _⟩ := hlift x 0
    exact ⟨z, hz, hx⟩
  have hY (w : V m) :
      ∃ z ∈ U ⊓ LinearMap.ker X.linear, Y.linear z = w ∧ L.linear z = 0 := by
    obtain ⟨z, hz, hx, hw, hL⟩ := hlift 0 w
    exact ⟨z, ⟨hz, LinearMap.mem_ker.mpr hx⟩, hw, hL⟩
  let slice (x : V a) (w : V m) := g (T (x, w))
  choose k Q E hk hQ hE hrun using fun x => hB.2.2 (slice x) n _ Y L hY
  obtain ⟨s, P, hP, hread, hs⟩ := graft n a (2 ^ m - 1) (V a) U X hX id k Q
    (fun x => ⟨hQ x, Nat.le_sub_one_of_lt (hk x)⟩)
  obtain ⟨S, hS, hmem⟩ := slice_union T E (fun x => B (slice x)) hE
  refine ⟨s, P, S, ?_, hP, hS, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hs
    exact hs.trans_lt (prefix_size a m)
  · intro z hz
    have hgood : Y z ∉ E (X z) := fun h => hz (hcoords z ▸ hmem (X z) (Y z) h)
    calc
      P.run z = (Q (X z)).run z := hread z
      _ = g (T (X z, Y z)) + L z := hrun (X z) z hgood
      _ = g (W z) + L z := by rw [hcoords]

/-- Each truth table can use the linear splitting with the smallest mean slice cost. -/
theorem mask_cost_step : WeakPrefixGraft → MaskCostStep := by
  intro graft a m _ B hB
  let Split := (V a × V m) ≃ₗ[F] V (a + m)
  let : Nonempty Split := ⟨LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod, V])⟩
  let : Finite Split := Finite.of_injective (fun T : Split => ⇑T) DFunLike.coe_injective
  let cost (T : Split) (g : V (a + m) → F) := uniformMean fun x => B (fun w => g (T (x, w)))
  have valid (T : Split) : MaskCost (a + m) (cost T) := fixed_split_cost graft hB T
  choose best hbest using fun g => Finite.exists_min (fun T => cost T g)
  refine ⟨fun g => cost (best g) g, ⟨fun g => (valid (best g)).1 g, ?_,
    fun g => (valid (best g)).2.2 g⟩, fun T g => hbest g T⟩
  intro g c
  let shifted := fun w => g w + c
  apply le_antisymm
  · exact (hbest shifted (best g)).trans_eq ((valid (best g)).2.1 g c)
  · exact (hbest g (best shifted)).trans_eq ((valid (best shifted)).2.1 g c).symm

end PolynomialSums
