module

public import RFT41C14PhysicalMasks
public import RFT41C14ActualFold
public import RFT41Uniform
public import Mathlib.Data.Nat.Choose.Basic

public section

/- No certificate, split place or finite rank data are assumed. The output rows still contain
actual ranks. -/
noncomputable section
namespace RF.T41.Fourteen.Rows
open RF.T41.Cyclic

/-- Time label modulo fourteen for counting the rows. -/
abbrev Label := @RF.T41.Fourteen.PhysicalLength.Key
/-- A single mask of order-fourteen labels. -/
abbrev Side := Finset Label

/-- Original incidences: p.1 is the coordinate-zero set A, p.2 the
Fourier-zero set B. The matrix is on B by the complement of A. -/
@[expose] def labelled (q : ℂ) : ℤ :=
  ∑ p : Masks, (-1 : ℤ)^(p.1.card + p.2.card) *
    (14 - (p.1.card : ℤ) - ((physical q p.2 p.1ᶜ).rank : ℤ))

/-- Unsigned total rank deficiency on a fixed ordered pair of widths. -/
@[expose] def mass (q : ℂ) (s t : ℕ) : ℤ :=
  ∑ p : Masks, if p.1.card = s ∧ p.2.card = t then
    (defect (actual q) p : ℤ) else 0

/-- Signed multiplicity of a sector under exchange and complementation. -/
@[expose] def weight (s t : ℕ) : ℤ :=
  (if s = t then 1 else 2) * (if s+t = 14 then 1 else 2) * (-1 : ℤ)^(s+t)

/-- d=t-s; the range has exactly the t from s through 14-s. -/
@[expose] def strip (q : ℂ) (s : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (15 - 2*s), weight s (s+d) * mass q s (s+d)

private def changeLabels : Masks ≃ Masks where
  toFun p := (p.2ᶜ,p.1)
  invFun p := (p.2,p.1ᶜ)
  left_inv := by rintro ⟨U,V⟩; simp
  right_inv := by rintro ⟨A,B⟩; simp

private theorem complement (V : Side) :
    (14 : ℤ) - ((Vᶜ : Side).card : ℤ) = V.card ∧
    (-1 : ℤ)^((Vᶜ : Side).card) = (-1)^V.card := by
  have h : V.card ≤ 14 := by simpa [Label,ZMod.card] using Finset.card_le_univ V
  have c : (Vᶜ : Side).card = 14 - V.card := by
    rw [Finset.card_compl]
    exact congrArg (fun x => x - V.card) (ZMod.card 14)
  constructor
  · omega
  · apply mul_right_cancel₀ (pow_ne_zero V.card (by norm_num : (-1 : ℤ) ≠ 0))
    rw [← pow_add, c, Nat.sub_add_cancel h, ← mul_pow]
    norm_num

private def toggle (U : Side) : Side :=
  if (0 : Label) ∈ U then U.erase 0 else insert 0 U

private theorem twice (U : Side) : toggle (toggle U) = U := by
  by_cases h : (0 : Label) ∈ U
  · simp [toggle,h,Finset.insert_erase h]
  · simp [toggle,h,Finset.erase_insert h]

private theorem alternating : (∑ U : Side, (-1 : ℤ)^U.card) = 0 := by
  let e : Side ≃ Side := ⟨toggle,toggle,twice,twice⟩
  have rev : (∑ U : Side, (-1 : ℤ)^U.card) = -(∑ U : Side, (-1 : ℤ)^U.card) := by
    calc
      _ = ∑ U : Side, (-1 : ℤ)^(e U).card :=
        (Equiv.sum_comp e (fun U : Side => (-1 : ℤ)^U.card)).symm
      _ = ∑ U : Side, -((-1 : ℤ)^U.card) := by
        refine Finset.sum_congr rfl ?_
        intro U _
        change (-1 : ℤ)^(toggle U).card = _
        unfold toggle
        by_cases h : (0 : Label) ∈ U
        · have k : (U.erase 0).card+1 = U.card := by
            calc
              _ = (insert 0 (U.erase 0)).card :=
                (Finset.card_insert_of_notMem (Finset.notMem_erase _ _)).symm
              _ = U.card := congrArg Finset.card (Finset.insert_erase h)
          rw [ite_eq_left h, ← k, pow_succ, mul_neg_one, neg_neg]
        · rw [ite_eq_right h, Finset.card_insert_of_notMem h, pow_succ, mul_neg_one]
      _ = _ := by rw [Finset.sum_neg_distrib]
  omega

private theorem column_sum :
    (∑ p : Masks, (-1 : ℤ)^(p.1.card+p.2.card) * (p.2.card : ℤ)) = 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro V _
  change (∑ U : Side, (-1 : ℤ)^(U.card+V.card) * (V.card : ℤ)) = 0
  simp_rw [pow_add, mul_assoc]
  rw [← Finset.sum_mul, alternating, zero_mul]

private theorem small_choose {x : ℕ}
    (e : x * Nat.factorial 13 * Nat.factorial (26-13) = Nat.factorial 26) :
    x = 10400600 := by
  norm_num [Nat.factorial] at e
  omega

theorem baseline :
    (∑ p : Masks, (-1 : ℤ)^(p.1.card+p.2.card) *
      ((min p.1.card p.2.card : ℕ) : ℤ)) = 10400600 := by
  have c : (26 : ℕ).choose 13 = 10400600 :=
    small_choose (Nat.choose_mul_factorial_mul_factorial (by decide : 13 ≤ 26))
  have h := RF.T41.Uniform.total (0 : Label) 13 (by exact ZMod.card 14)
  rw [show (2 : ℕ)*13 = 26 by decide, c] at h
  simpa only [Nat.cast_ofNat] using h

private theorem reindex (q : ℂ) :
    labelled q = -10400600 + ∑ p : Masks, signed (actual q) p := by
  unfold labelled
  rw [← Equiv.sum_comp changeLabels
    (fun p : Masks => (-1 : ℤ)^(p.1.card+p.2.card) *
      (14 - (p.1.card : ℤ) - ((physical q p.2 p.1ᶜ).rank : ℤ)))]
  calc
    _ = ∑ p : Masks,
        ((-1 : ℤ)^(p.1.card+p.2.card) * (p.2.card : ℤ) -
         (-1 : ℤ)^(p.1.card+p.2.card) * ((min p.1.card p.2.card : ℕ) : ℤ) +
         signed (actual q) p) := by
      refine Finset.sum_congr rfl ?_
      rintro ⟨U,V⟩ _
      have cap : (physical q U V).rank ≤ min U.card V.card := by
        apply le_min
        · simpa using Matrix.rank_le_card_height (physical q U V)
        · simpa using Matrix.rank_le_card_width (physical q U V)
      obtain ⟨hc,hs⟩ := complement V
      change (-1 : ℤ)^((Vᶜ : Side).card+U.card) *
        (14-((Vᶜ : Side).card : ℤ)-((physical q U (Vᶜ)ᶜ).rank : ℤ)) =
          (-1 : ℤ)^(U.card+V.card) * (V.card : ℤ) -
          (-1 : ℤ)^(U.card+V.card) * ((min U.card V.card : ℕ) : ℤ) +
          (-1 : ℤ)^(U.card+V.card) * ((min U.card V.card - (physical q U V).rank : ℕ) : ℤ)
      rw [compl_compl, hc, Nat.cast_sub cap, pow_add, hs, ← pow_add,
        Nat.add_comm V.card U.card]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, column_sum, baseline, zero_sub]

private theorem by_size (q : ℂ) (w : Widths) :
    multiplicity w * bucket (actual q) w =
      weight w.1.val w.2.val * mass q w.1.val w.2.val := by
  unfold bucket mass
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  have pair : widths p = w ↔ p.1.card = w.1.val ∧ p.2.card = w.2.val := by
    constructor
    · intro h
      exact ⟨congrArg (fun z : Widths => z.1.val) h,congrArg (fun z : Widths => z.2.val) h⟩
    · rintro ⟨a,b⟩
      exact Prod.ext (Fin.ext a) (Fin.ext b)
  by_cases h : widths p = w
  · obtain ⟨a,b⟩ := pair.mp h
    rw [ite_eq_left h, ite_eq_left (pair.mp h)]
    unfold signed weight multiplicity
    simp only [a,b,mul_assoc]
  · rw [ite_eq_right h, ite_eq_right (mt pair.mpr h), mul_zero, mul_zero]

private theorem row_eq (q : ℂ) (s : ℕ) (hs : s < 8) :
    strip q s =
    ∑ w ∈ sectors.filter (fun w => w.1.val = s),
      weight w.1.val w.2.val * mass q w.1.val w.2.val := by
  unfold strip
  let pos : ∀ d ∈ Finset.range (15-2*s), Widths :=
    fun d hd => (⟨s, by omega⟩, ⟨s+d, by have := Finset.mem_range.mp hd; omega⟩)
  refine Finset.sum_bij pos ?_ ?_ ?_ ?_
  · intro d hd
    have := Finset.mem_range.mp hd
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    change s ≤ s+d ∧ s + (s+d) ≤ 14
    omega
  · intro d hd e he a
    have h := congrArg (fun w : Widths => w.2.val) a
    change s+d = s+e at h
    omega
  · intro w hw
    obtain ⟨hw,h⟩ := Finset.mem_filter.mp hw
    obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hw).2
    have hd : w.2.val - s ∈ Finset.range (15-2*s) := Finset.mem_range.mpr (by omega)
    refine ⟨_,hd,Prod.ext ?_ ?_⟩
    · exact Fin.ext h.symm
    · apply Fin.ext
      change s+(w.2.val-s) = w.2.val
      omega
  · exact fun _ _ => rfl

/-- The integral, original-label signed sum, not a numerical assertion
about any of the eight short-width rows. -/
theorem labelled_by_rows {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    labelled q = -10400600 + ∑ s ∈ Finset.range 8, strip q s := by
  rw [reindex, signed_fold q hq]
  apply congrArg (fun z : ℤ => -10400600 + z)
  calc
    _ = ∑ w ∈ sectors, weight w.1.val w.2.val * mass q w.1.val w.2.val :=
      Finset.sum_congr rfl fun w _ => by_size q w
    _ = ∑ w ∈ sectors, ∑ s ∈ Finset.range 8,
            if w.1.val = s then weight w.1.val w.2.val * mass q w.1.val w.2.val else 0 := by
      refine Finset.sum_congr rfl ?_
      intro w hw
      obtain ⟨h,k⟩ := (Finset.mem_filter.mp hw).2
      have hm : w.1.val ∈ Finset.range 8 := Finset.mem_range.mpr (by omega)
      simp [hm]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro s hs
      rw [row_eq q s (Finset.mem_range.mp hs), Finset.sum_filter]

end RF.T41.Fourteen.Rows
