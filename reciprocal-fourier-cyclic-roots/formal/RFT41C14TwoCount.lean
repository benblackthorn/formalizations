module

public import RFT41C14TwoRank
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Powerset

public section

/- Width 0,1,2 closure only. Arithmetic on the two residue classes is via bijections; no
enumeration of mask pairs. -/
noncomputable section
namespace RF.T41.Fourteen.Rows
open scoped Classical

/-- Indices whose canonical representatives have the prescribed residue. -/
@[expose] def fibre {p : ℕ} (b : Fin p) : Side :=
  Finset.univ.filter fun i : Label => i.val % p = b.val

theorem mem_fibre {p : ℕ} {b : Fin p} {i : Label} :
    i ∈ fibre b ↔ i.val % p = b.val := by simp [fibre]

/-- Explicit quotient/remainder inverse. Only the small sizes at p=2
and p=7 will be specialized. The inverse does not enumerate labels. -/
private theorem tile {p : ℕ} (b : Fin p) (m : ℕ)
    (out : ∀ x : ℕ, x < 14 → x%p = b.val → x/p < m ∧ (x/p)*p+b.val = x)
    (back : ∀ y : ℕ, y < m →
      y*p+b.val < 14 ∧ (y*p+b.val)%p = b.val ∧ (y*p+b.val)/p = y) :
    (fibre b).card = m := by
  let addr (y : Fin m) : Label := ((y.val*p+b.val : ℕ) : Label)
  have av (y : Fin m) : (addr y).val = y.val*p+b.val := by
    unfold addr Label
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (back y.val y.isLt).1]
  have am (y : Fin m) : addr y ∈ fibre b := by
    rw [mem_fibre, av]
    exact (back y.val y.isLt).2.1
  have dec (i : ↥(fibre b)) := out i.val.val (ZMod.val_lt i.val) (mem_fibre.mp i.property)
  let e : ↥(fibre b) ≃ Fin m := {
    toFun := fun i => ⟨i.val.val / p,(dec i).1⟩
    invFun := fun y => ⟨addr y,am y⟩
    left_inv := by
      intro i
      apply Subtype.ext
      apply ZMod.val_injective
      change (addr ⟨i.val.val/p,(dec i).1⟩).val = i.val.val
      rw [av]
      exact (dec i).2
    right_inv := by
      intro y
      apply Fin.ext
      change (addr y).val / p = y.val
      rw [av]
      exact (back y.val y.isLt).2.2 }
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr e

theorem parity_card (b : Fin 2) : (fibre b).card = 7 := by
  apply tile b 7 <;> intros <;> omega

theorem key_card (b : Fin 7) : (fibre b).card = 2 := by
  apply tile b 2 <;> intros <;> omega

/-- The nonempty qualifier is essential: the empty mask sits in every
residue fibre. -/
private theorem tagged {p n : ℕ} (hp : 0 < p) (hn : 0 < n) (U : Side) :
    indicator p n U = ∑ b : Fin p,
      if U ∈ Finset.powersetCard n (fibre b) then (1:ℤ) else 0 := by
  unfold indicator
  by_cases h : U.card = n ∧ OneResidue p U
  · rw [ite_eq_left h]
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    let b : Fin p := ⟨x.val%p, Nat.mod_lt _ hp⟩
    have good : U ∈ Finset.powersetCard n (fibre b) := by
      exact Finset.mem_powersetCard.mpr ⟨fun i hi => mem_fibre.mpr (h.2 i hi x hx),h.1⟩
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_left good]
    · intro c _ ne
      apply ite_eq_right
      intro hc
      have eq := mem_fibre.mp ((Finset.mem_powersetCard.mp hc).1 hx)
      exact ne (Fin.ext eq.symm)
    · intro hb
      exact False.elim (hb (Finset.mem_univ b))
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero ?_
    intro b _
    apply ite_eq_right
    intro hb
    obtain ⟨hU,hc⟩ := Finset.mem_powersetCard.mp hb
    exact h ⟨hc,fun i hi k hk => (mem_fibre.mp (hU hi)).trans (mem_fibre.mp (hU hk)).symm⟩

theorem indicator_sum {p m n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (hc : ∀ b : Fin p, (fibre b).card = m) :
    (∑ U : Side, indicator p n U) = (p : ℤ) * (m.choose n : ℤ) := by
  simp_rw [tagged hp hn]
  rw [Finset.sum_comm]
  have one (b : Fin p) :
      (∑ U : Side, if U ∈ Finset.powersetCard n (fibre b) then (1:ℤ) else 0) =
        (m.choose n : ℤ) := by
    have cut : Finset.univ.filter (fun U : Side =>
        U ∈ Finset.powersetCard n (fibre b)) = Finset.powersetCard n (fibre b) := by
      ext U
      simp
    rw [← Finset.sum_filter, cut, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_powersetCard, hc]
  simp_rw [one]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem outer_sum (f g : Side → ℤ) :
    (∑ p : Masks, f p.1 * g p.2) = (∑ U, f U) * (∑ V, g V) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro U _
  rw [Finset.mul_sum]

/-- Both orientations live inside the square. For t>2 the second
orientation vanishes as a binomial coefficient, not by a symmetry factor. -/
theorem ordered_two {q : ℂ} (hq : IsPrimitiveRoot q 14) (t : ℕ) (ht : 2 ≤ t) :
    mass q 2 t =
      (7 * ((2 : ℕ).choose 2 : ℤ)) * (2 * ((7 : ℕ).choose t : ℤ)) +
      (2 * ((7 : ℕ).choose 2 : ℤ)) * (7 * ((2 : ℕ).choose t : ℤ)) := by
  unfold mass
  calc
    _ = ∑ p : Masks, (indicator 7 2 p.1 * indicator 2 t p.2 +
        indicator 2 2 p.1 * indicator 7 t p.2) := by
      refine Finset.sum_congr rfl ?_
      rintro ⟨U,V⟩ _
      exact loss_two hq t ht U V
    _ = _ := by
      have pos : 0 < t := by omega
      rw [Finset.sum_add_distrib, outer_sum (indicator 7 2) (indicator 2 t),
        outer_sum (indicator 2 2) (indicator 7 t),
        indicator_sum (by decide : 0 < 7) (by decide : 0 < 2) key_card,
        indicator_sum (by decide : 0 < 2) pos parity_card,
        indicator_sum (by decide : 0 < 2) (by decide : 0 < 2) parity_card,
        indicator_sum (by decide : 0 < 7) pos key_card]; norm_num

theorem strip_two {q : ℂ} (hq : IsPrimitiveRoot q 14) : strip q 2 = 336 := by
  calc
    _ = ∑ d ∈ Finset.range 11, weight 2 (2+d) *
      ((7 * ((2 : ℕ).choose 2 : ℤ)) * (2 * ((7 : ℕ).choose (2+d) : ℤ)) +
       (2 * ((7 : ℕ).choose 2 : ℤ)) * (7 * ((2 : ℕ).choose (2+d) : ℤ))) := by
      unfold strip
      refine Finset.sum_congr rfl ?_
      intro d _
      rw [ordered_two hq (2+d) (by omega)]
    _ = _ := by norm_num [Finset.sum_range_succ,weight,Nat.choose]

theorem strip_small {q : ℂ} (hq : IsPrimitiveRoot q 14) (s : ℕ)
    (hs : s ≤ 1) : strip q s = 0 := by
  unfold strip
  refine Finset.sum_eq_zero ?_
  intro d _
  suffices mass q s (s+d) = 0 by rw [this,mul_zero]
  unfold mass
  refine Finset.sum_eq_zero ?_
  rintro ⟨U,V⟩ _
  change (if U.card = s ∧ V.card = s+d then (defect (actual q) (U,V) : ℤ) else 0) = 0
  split_ifs with h
  · have hz : min U.card V.card - actual q (U,V) = 0 := by
      by_cases pos : s = 0
      · omega
      · have r := rank_pos hq U V (by omega) (by omega)
        omega
    change ((min U.card V.card - actual q (U,V) : ℕ) : ℤ) = 0
    rw [hz,Nat.cast_zero]
  · rfl

/-- Literal remainder. No unproved numerical bin is supplied as a hypothesis. -/
theorem through_two {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    labelled q = -10400264 + strip q 3 + strip q 4 + strip q 5 +
      strip q 6 + strip q 7 := by
  rw [labelled_by_rows hq]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [strip_small hq 0 (by decide), strip_small hq 1 (by decide),strip_two hq]
  ring

end RF.T41.Fourteen.Rows
