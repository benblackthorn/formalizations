module

public import PEStaggerRecords

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → flag
open PolylogExtractors.Cuts renaming State → LowPart

/-! # The information hidden by each restricted view -/

section

namespace PolylogExtractors.Stagger.Draw
open Info
open Classical
variable {Ω : Type} {r l M d : ℕ} (a : Draw Ω r l M d)
  (s : Finset (Fin r)) (t : Fin M)

theorem deletes {i : Fin r} : Gives (a.kept s) (a.kept (s.erase i)) := by
  intro x y h
  exact (a.kept_eq _ x y).mpr fun j hj =>
    (a.kept_eq s x y).mp h j (Finset.mem_of_mem_erase hj)

theorem restores {i : Fin r} {x y : Ω}
    (e : a.kept (s.erase i) x = a.kept (s.erase i) y)
    (h : a.digit i x = a.digit i y) : a.kept s x = a.kept s y := by
  apply (a.kept_eq s x y).mpr
  intro j hj
  by_cases b : j = i
  · subst j; exact h
  exact (a.kept_eq _ x y).mp e j (Finset.mem_erase.mpr ⟨b,hj⟩)

theorem hide_coarse (i : Fin r) : Gives (a.coarseView s t i) (a.partialView s t i) :=
  by
    intro x y e
    simp only [coarseView,context,join_eq] at e
    exact Prod.ext e.1 (a.deletes s e.2)

theorem hide_full (i : Fin r) : Gives (a.fullView s t i) (a.walkView s t i) :=
  by
    intro x y e
    simp only [fullView,context,starts,join_eq] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 (a.deletes s e.2.2))

theorem key_partial (i : Fin r) :
    Gives (a.hidden s i) (join (a.row i) (a.partialView s t i)) := by
  intro x y e
  obtain ⟨hk,hx,hc⟩ := (show a.kept (s.erase i) x = a.kept (s.erase i) y ∧
    a.array x = a.array y ∧ a.coins x = a.coins y by simpa only [hidden, side, join_eq] using e)
  exact Prod.ext (congrFun hx i) (Prod.ext (a.back_known s t i (Prod.ext hx hk)) hk)

theorem key_walk (i : Fin r) :
    Gives (a.hidden s i) (join (a.row i) (a.walkView s t i)) := by
  intro x y e
  have h := a.key_partial s t i e
  simp only [hidden,side,join_eq] at e
  simp only [partialView,join_eq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext e.2.2 e.1))

end PolylogExtractors.Stagger.Draw

end

/-! ## Per-row and global charges for suppressing parts of the seed -/

section

namespace PolylogExtractors.Stagger.Draw

open ApproximateDuality Finset Info
open Classical

variable {Ω β γ : Type} [Fintype Ω] {r l M d : ℕ} (a : Draw Ω r l M d)
  (p : Law Ω) (s : Finset (Fin r)) (t : Fin M)

/-- The logarithmic deficit of one coarse interval. -/
@[expose] def deficit (i : Fin r) := 12 - givenH p (a.digit i) (a.hidden s i)

/-- Penalty for hiding the row's coarse offset when walk coins are unknown. -/
@[expose] def noWalk (i : Fin r) :=
  rowCharge p (a.row i) (a.coarseView s t i) (a.partialView s t i)

/-- Penalty for hiding the row's coarse offset with walk coins known. -/
@[expose] def withWalk (i : Fin r) :=
  rowCharge p (a.row i) (a.fullView s t i) (a.walkView s t i)

/-- Beyond the revealed prefix, penalty for hiding the walk coins. -/
@[expose] def walkCost (i : Fin r) (j : Slot l M) (x : Ω) :=
  flag (¬ a.mask s t x i j) *
    rowCharge p (a.row i) (a.fullView s t i) (a.coarseView s t i) j x

/-- Beyond the revealed prefix, penalty for using a uniform 512-bit letter distribution. -/
@[expose] def letterCost (i : Fin r) (j : Slot l M) (x : Ω) :=
  flag (¬ a.mask s t x i j) *
    flatCharge p (fun y => a.array y i j) (prior (a.row i) (a.fullView s t i) j) 512 x

theorem row_bound (i : Fin r) {V : Ω → β} {W : Ω → γ}
    (h : Gives V W) (hd : Gives (join (a.digit i) W) V)
    (hu : Gives (a.hidden s i) (join (a.row i) W)) :
    ∑ j, mean p (rowCharge p (a.row i) V W j) ≤ a.deficit p s i := by
  refine (charge_row p _ h).trans ?_
  refine le_trans (sub_le_sub_left (cond_decreases p (a.row i) hd) _) ?_
  rw [cond_switch]
  exact sub_le_sub (cond_size p high_card _ _) (cond_decreases p _ hu)

theorem noWalk_sum (i : Fin r) :
    ∑ j, mean p (a.noWalk p s t i j) ≤ a.deficit p s i := by
  refine a.row_bound p s i (a.hide_coarse s t i) ?_ (a.key_partial s t i)
  intro x y e
  simp only [partialView, join_eq] at e
  exact Prod.ext e.2.1 (a.restores s e.2.2 e.1)

theorem withWalk_sum (i : Fin r) :
    ∑ j, mean p (a.withWalk p s t i j) ≤ a.deficit p s i := by
  refine a.row_bound p s i (a.hide_full s t i) ?_ (a.key_walk s t i)
  intro x y e
  simp only [walkView, starts, join_eq] at e
  exact Prod.ext e.2.1 (Prod.ext e.2.2.1 (a.restores s e.2.2.2 e.1))

end PolylogExtractors.Stagger.Draw

end

/-! ## Total cost of the walk and of the hidden letters -/

section

namespace PolylogExtractors.Stagger.Draw
open ApproximateDuality Finset Info
open Classical
variable {Ω : Type} [Fintype Ω] {r l M d : ℕ} (a : Draw Ω r l M d)
  (p : Law Ω) (s : Finset (Fin r)) (t : Fin M)

theorem walkCost_sum :
    (∑ i, ∑ j, mean p (a.walkCost p s t i j)) ≤
      givenH p a.array (a.kept s) - givenH p a.array (a.starts s) :=
  suffix_information p a.array (V := a.starts s) Gives.right
    (a.mask_known s t) (a.mask_down s t)

theorem letterCost_sum :
    (∑ i, ∑ j, mean p (a.letterCost p s t i j)) ≤
      (volume r l M:ℝ) - givenH p a.array (a.starts s) := by
  have h := suffix_uniform p a.array letter_card
    (W := a.starts s) (Gives.right.trans (a.mask_known s t)) (a.mask_down s t)
  simp only [volume, Slot, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h ⊢
  exact h

theorem walkCost_nonneg (i : Fin r) (j : Slot l M) (x : Ω) :
    0 ≤ a.walkCost p s t i j x :=
  mul_nonneg (flag_nonneg _) (penalty_nonneg _)

theorem letterCost_nonneg (i : Fin r) (j : Slot l M) (x : Ω) :
    0 ≤ a.letterCost p s t i j x :=
  mul_nonneg (flag_nonneg _) (penalty_nonneg _)

/-- Combined penalties for hiding the coarse offset and walk coins. -/
@[expose] def risk (i : Fin r) (j : Slot l M) (x : Ω) :=
  a.noWalk p s t i j x + a.withWalk p s t i j x + a.walkCost p s t i j x

/-- Total local penalty including the comparison with a uniform letter. -/
@[expose] def debt (i : Fin r) (j : Slot l M) (x : Ω) :=
  a.risk p s t i j x + a.letterCost p s t i j x

theorem risk_nonneg (i : Fin r) (j : Slot l M) (x : Ω) : 0 ≤ a.risk p s t i j x :=
  add_nonneg (add_nonneg (penalty_nonneg _) (penalty_nonneg _))
    (a.walkCost_nonneg p s t i j x)

theorem debt_nonneg (i : Fin r) (j : Slot l M) (x : Ω) : 0 ≤ a.debt p s t i j x :=
  add_nonneg (a.risk_nonneg p s t i j x) (a.letterCost_nonneg p s t i j x)

end PolylogExtractors.Stagger.Draw

end

/-! ## Summing the two sorts of charges -/

section

namespace PolylogExtractors.Stagger.Draw

open ApproximateDuality Finset Info

variable {Ω : Type} [Fintype Ω] {r l M d : ℕ} (a : Draw Ω r l M d)
  (p : Law Ω) (s : Finset (Fin r)) (t : Fin M)

/-- Sum over one row of the penalties for hiding offset information. -/
@[expose] def rowRisk (i : Fin r) (x : Ω) := ∑ j, a.risk p s t i j x
/-- Sum of all seed and letter penalties over one row. -/
@[expose] def rowDebt (i : Fin r) (x : Ω) := ∑ j, a.debt p s t i j x

theorem risk_le (i : Fin r) (j : Slot l M) (x : Ω) :
    a.risk p s t i j x ≤ a.rowRisk p s t i x :=
  single_le_sum (f := fun j => a.risk p s t i j x)
    (fun k _ => a.risk_nonneg p s t i k x) (mem_univ j)

theorem risk_total {B : ℝ}
    (hD : ∑ i ∈ s, a.deficit p s i ≤ 4*B)
    (hI : ent p a.array - givenH p a.array (a.starts s) ≤ B) :
    ∑ i ∈ s, mean p (a.rowRisk p s t i) ≤ 9*B := by
  have h₁ := (sum_le_sum (s := s) fun i _ => a.noWalk_sum p s t i).trans hD
  have h₂ := (sum_le_sum (s := s) fun i _ => a.withWalk_sum p s t i).trans hD
  have h₃ : (∑ i ∈ s, ∑ j, mean p (a.walkCost p s t i j)) ≤ B := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s) ?_) ?_
    · intro i _ _
      exact sum_nonneg fun j _ => sum_nonneg fun x _ =>
        mul_nonneg (p.nonneg x) (a.walkCost_nonneg p s t i j x)
    exact (a.walkCost_sum p s t).trans
      ((sub_le_sub (cond_upper p _ _) le_rfl).trans hI)
  have e (i : Fin r) : mean p (a.rowRisk p s t i) =
      (∑ j, mean p (a.noWalk p s t i j)) + (∑ j, mean p (a.withWalk p s t i j)) +
      (∑ j, mean p (a.walkCost p s t i j)) := by
    rw [show mean p (a.rowRisk p s t i) = ∑ j, mean p (a.risk p s t i j)
      from mean_sum p univ (a.risk p s t i)]
    change (∑ j, mean p (fun x => a.noWalk p s t i j x + a.withWalk p s t i j x +
      a.walkCost p s t i j x)) = _
    simp only [mean_add, sum_add_distrib]
  simp_rw [e]
  rw [sum_add_distrib, sum_add_distrib]
  linarith only [h₁,h₂,h₃]

theorem debt_total {B F : ℝ}
    (hR : ∑ i ∈ s, mean p (a.rowRisk p s t i) ≤ 9*B)
    (hX : (volume r l M:ℝ) - givenH p a.array (a.starts s) ≤ F+B) :
    ∑ i ∈ s, mean p (a.rowDebt p s t i) ≤ F+10*B := by
  have h₃ : (∑ i ∈ s, ∑ j, mean p (a.letterCost p s t i j)) ≤ F+B := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s) ?_)
      ((a.letterCost_sum p s t).trans hX)
    exact fun i _ _ => sum_nonneg fun j _ => sum_nonneg fun x _ =>
      mul_nonneg (p.nonneg x) (a.letterCost_nonneg p s t i j x)
  have e (i : Fin r) : mean p (a.rowDebt p s t i) =
      mean p (a.rowRisk p s t i) + (∑ j, mean p (a.letterCost p s t i j)) := by
    rw [← mean_sum, ← mean_add]
    exact mean_congr fun x _ => sum_add_distrib
  simp_rw [e]
  rw [sum_add_distrib]
  linarith only [hR,h₃]

end PolylogExtractors.Stagger.Draw

end

/-! ## Jump and weak-letter charges at hidden positions on outcomes of positive mass -/

section

namespace PolylogExtractors.Stagger.Draw

open ApproximateDuality Finset Info
open Classical

variable {Ω : Type} [Fintype Ω] {r l M d : ℕ} (a : Draw Ω r l M d)
  (p : Law Ω) (s : Finset (Fin r)) (t : Fin M)

/-- The letter’s surprise given the partial view and earlier letters in its row is below 384
bits. -/
@[expose] def weak (i : Fin r) (j : Slot l M) (x : Ω) :=
  info p (a.row i) (a.partialView s t i) j x < 384

/-- Revealing the walk coins reduces the letter's conditional surprise by over 12 bits. -/
@[expose] def jump (i : Fin r) (j : Slot l M) (x : Ω) :=
  info p (a.row i) (a.walkView s t i) j x + 12 <
    info p (a.row i) (a.partialView s t i) j x

variable {x : Ω}

theorem bounded_costs (i : Fin r) (j : Slot l M) (u : ¬ a.mask s t x i j)
    (h : a.risk p s t i j x < 1) :
    a.noWalk p s t i j x < 1 ∧ a.withWalk p s t i j x < 1 ∧
    rowCharge p (a.row i) (a.fullView s t i) (a.coarseView s t i) j x < 1 := by
  have h₁ : 0 ≤ a.noWalk p s t i j x := penalty_nonneg _
  have h₂ : 0 ≤ a.withWalk p s t i j x := penalty_nonneg _
  have h₃ : 0 ≤ rowCharge p (a.row i) (a.fullView s t i) (a.coarseView s t i) j x :=
    penalty_nonneg _
  rw [risk, walkCost, flag, ite_eq_left u, one_mul] at h
  exact ⟨by linarith only [h,h₂,h₃], by linarith only [h,h₁,h₃], by linarith only [h,h₁,h₂]⟩

theorem jump_charged (hx : 0 < p.mass x) (i : Fin r) (j : Slot l M)
    (u : ¬ a.mask s t x i j) (h : a.jump p s t i j x) :
    1 ≤ a.risk p s t i j x := by
  by_contra! b
  obtain ⟨h₁,h₂,h₃⟩ := a.bounded_costs p s t i j u b
  have c₁ := abs_le.mp (charge_close p _ _ _ hx h₁)
  have c₂ := abs_le.mp (charge_close p _ _ _ hx h₂)
  have c₃ := abs_le.mp (charge_close p _ _ _ hx h₃)
  unfold jump info at h
  linarith only [c₁.1,c₂.2,c₃.1,h]

theorem weak_charged (hx : 0 < p.mass x) (i : Fin r) (j : Slot l M)
    (u : ¬ a.mask s t x i j) (h : a.weak p s t i j x) :
    1 ≤ a.debt p s t i j x := by
  by_contra! b
  have hr : a.risk p s t i j x < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (a.letterCost_nonneg p s t i j x)) b
  have hf : a.letterCost p s t i j x < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_left (a.risk_nonneg p s t i j x)) b
  obtain ⟨h₁,_,h₃⟩ := a.bounded_costs p s t i j u hr
  rw [letterCost, flag, ite_eq_left u, one_mul] at hf
  have c₁ := abs_le.mp (charge_close p _ _ _ hx h₁)
  have c₃ := abs_le.mp (charge_close p _ _ _ hx h₃)
  have cf := abs_le.mp (flat_close p _ _ hx hf)
  unfold weak info at h
  change -4 ≤ surprise p (fun y => a.row i y j)
    (prior (a.row i) (a.fullView s t i) j) x - (512:ℕ) ∧ _ at cf
  rw [Nat.cast_ofNat] at cf
  linarith only [c₁.2,c₃.2,cf.1,h]

theorem letter_gain (hx : 0 < p.mass x) (i : Fin r) (j : Slot l M) :
    368 * (1 - flag (a.weak p s t i j x) - flag (a.jump p s t i j x) -
      a.rowRisk p s t i x) ≤ info p (a.row i) (a.fullView s t i) j x := by
  have h₀ : 0 ≤ info p (a.row i) (a.fullView s t i) j x := surprise_nonneg p _ _ hx
  have hr := a.risk_le p s t i j x
  have hq := (a.risk_nonneg p s t i j x).trans hr
  by_cases w : a.weak p s t i j x
  · rw [flag, ite_eq_left w]
    linarith only [h₀,hq,flag_nonneg (a.jump p s t i j x)]
  rw [flag, ite_eq_right w]
  by_cases g : a.jump p s t i j x
  · rw [flag, ite_eq_left g]
    linarith only [h₀,hq]
  rw [flag, ite_eq_right g]
  rcases le_or_gt 1 (a.risk p s t i j x) with he|he
  · linarith only [h₀,hr,he]
  have h₂ : a.withWalk p s t i j x < 1 :=
    lt_of_le_of_lt ((le_add_of_nonneg_left
      (show 0 ≤ a.noWalk p s t i j x from penalty_nonneg _)).trans
        (le_add_of_nonneg_right (a.walkCost_nonneg p s t i j x))) he
  have c₂ := abs_le.mp (charge_close p _ _ _ hx h₂)
  unfold weak info at w
  unfold jump info at g
  unfold info
  linarith only [w,g,c₂.1,hq]

end PolylogExtractors.Stagger.Draw

end

/-! ## Marking coarse intervals without using their own index -/

section

namespace PolylogExtractors.Stagger.Draw

open ApproximateDuality Finset Info
open Classical

variable {Ω β : Type} [Fintype Ω] {r l M d : ℕ} (a : Draw Ω r l M d)
  (p : Law Ω) (s : Finset (Fin r)) (t : Fin M)

/-- At the walk's fine offset in interval `c`, surprise drops by over 12 bits. -/
@[expose] def jumped (i : Fin r) (x : Ω) (c : High) :=
  a.jump p s t i (location t c (a.pick (a.coins x) i)) x

/-- Fine offsets selecting letters of conditional surprise below 384 bits in interval `c`. -/
@[expose] def bins (i : Fin r) (x : Ω) (c : High) :=
  univ.filter fun z : LowPart l => a.weak p s t i (location t c z) x

/-- A bin too dense for the sparse-hit estimate. -/
@[expose] def rich (i : Fin r) (x : Ω) (c : High) :=
  2^l < 2^36 * (a.bins p s t i x c).card

/-- Weak offsets in the chosen interval, discarded if their density exceeds 2⁻³⁶. -/
@[expose] def rare (i : Fin r) (x : Ω) :=
  if a.rich p s t i x (a.digit i x) then ∅ else a.bins p s t i x (a.digit i x)

private theorem info_eq {X : Ω → Slot l M → Letter} {W : Ω → β} {x y : Ω} (j : Slot l M)
    (hx : X x = X y) (hw : W x = W y) :
    info p X W j x = info p X W j y := by
  unfold info surprise
  rw [prob_congr p (fun z => X z j) _ (congrFun hx j)
    ((prior_eq _ _ _ _ _).mpr ⟨fun _ _ => congrFun hx _,hw⟩)]

theorem jumped_known (i : Fin r) : Gives (a.hidden s i) (a.jumped p s t i) := by
  intro x y h
  have h₁ := a.key_partial s t i h
  have h₂ := a.key_walk s t i h
  have he : a.coins x = a.coins y := by
    simp only [hidden,side,join_eq] at h
    exact h.2.2
  funext c
  rw [jumped, jumped, he, jump, jump]
  simp only [join_eq] at h₁ h₂
  rw [info_eq p (X := a.row i) (W := a.walkView s t i) _ h₂.1 h₂.2,
    info_eq p (X := a.row i) (W := a.partialView s t i) _ h₁.1 h₁.2]

theorem bins_known (i : Fin r) :
    Gives (join a.array (a.kept (s.erase i))) (a.bins p s t i) := by
  intro x y h
  have he : a.partialView s t i x = a.partialView s t i y :=
    Prod.ext (a.back_known s t i h) ((join_eq _ _ x y).mp h).2
  have hx : a.row i x = a.row i y := congrFun (congrArg Prod.fst h) i
  funext c
  ext z
  rw [bins, bins, mem_filter, mem_filter, weak, weak, info_eq p _ hx he]

theorem rich_known (i : Fin r) : Gives (a.hidden s i) (a.rich p s t i) := by
  intro x y h
  simp only [hidden,side,join_eq] at h
  have he : join a.array (a.kept (s.erase i)) x = join a.array (a.kept (s.erase i)) y :=
    Prod.ext h.2.1 h.1
  funext c
  simp only [rich, a.bins_known p s t i he]

theorem rare_small (i : Fin r) (x : Ω) :
    2^36 * (a.rare p s t i x).card ≤ 2^l := by
  rw [rare]
  split
  · simp
  · exact le_of_not_gt (by assumption)

variable {x : Ω} {i : Fin r}

theorem later_jump (hx : 0 < p.mass x) (hi : i ∈ s) (c : High)
    (hc : a.digit i x < c) (h : a.jumped p s t i x c) : 1 ≤ a.rowRisk p s t i x := by
  have u : ¬ a.mask s t x i (location t c (a.pick (a.coins x) i)) :=
    not_or.mpr ⟨not_not.mpr hi,not_lt_of_ge (location_after t hc _)⟩
  exact (a.jump_charged p s t hx i _ u h).trans (a.risk_le p s t i _ x)

theorem later_weak (hx : 0 < p.mass x) (hi : i ∈ s) (c : High)
    (hc : a.digit i x < c) :
    ((a.bins p s t i x c).card:ℝ) ≤ a.rowDebt p s t i x := by
  let A := a.bins p s t i x c
  calc
    _ = ∑ _z ∈ A, (1:ℝ) := by simp [A]
    _ ≤ ∑ z ∈ A, a.debt p s t i (location t c z) x := by
      refine sum_le_sum fun z hz => a.weak_charged p s t hx i _ ?_ (mem_filter.mp hz).2
      exact not_or.mpr ⟨not_not.mpr hi,not_lt_of_ge (location_after t hc z)⟩
    _ = ∑ j ∈ A.image (location t c), a.debt p s t i j x :=
      by rw [sum_image (location_inj t c).injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun j _ _ => a.debt_nonneg p s t i j x

end PolylogExtractors.Stagger.Draw

end
