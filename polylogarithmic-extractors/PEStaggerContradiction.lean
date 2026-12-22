module

public import PEStaggerBins

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → flag
open PolylogExtractors.Cuts renaming State → LowPart

/-! # Bounding the two kinds of exceptional target letter -/

section

namespace PolylogExtractors.Stagger.Draw

open ApproximateDuality Finset Info
open Classical

variable {Ω : Type} [Fintype Ω] {r l M d : ℕ} (a : Draw Ω r l M d)
  (p : Law Ω) (s : Finset (Fin r)) (t : Fin M)

/-- The reciprocal density cutoff, divided by the bin length. -/
@[expose] def price (l : ℕ) : ℝ := 2^36 / 2^l

/-- Indicator that the walk selects a retained weak offset in this row. -/
@[expose] def hit (i : Fin r) (x : Ω) :=
  flag (a.pick (a.coins x) i ∈ a.rare p s t i x)

theorem jump_rate {i : Fin r} (hi : i ∈ s) :
    mean p (fun x => flag (a.jump p s t i (a.index t i x) x)) ≤
      16 / 2^12 + a.deficit p s i + mean p (a.rowRisk p s t i) := by
  refine (last_mark p (a.digit i) (a.hidden s i) high_card
    (a.jumped p s t i) (a.jumped_known p s t i)).trans (add_le_add le_rfl ?_)
  refine mean_mono fun x hx => ?_
  rw [flag]
  split
  · rename_i h
    obtain ⟨c,hc,u⟩ := h
    exact a.later_jump p s t hx hi c hc u
  · exact (a.risk_nonneg p s t i (a.index t i x) x).trans (a.risk_le p s t i _ x)

theorem rich_rate {i : Fin r} (hi : i ∈ s) :
    mean p (fun x => flag (a.rich p s t i x (a.digit i x))) ≤
      16 / 2^12 + a.deficit p s i + price l * mean p (a.rowDebt p s t i) := by
  refine (last_mark p (a.digit i) (a.hidden s i) high_card
    (a.rich p s t i) (a.rich_known p s t i)).trans (add_le_add le_rfl ?_)
  rw [← mean_scale]
  refine mean_mono fun x hx => ?_
  rw [flag,price]
  split
  · rename_i h
    obtain ⟨c,hc,u⟩ := h
    have e : (2:ℝ)^l ≤ 2^36 * ((a.bins p s t i x c).card:ℝ) := by
      unfold rich at u
      exact_mod_cast u.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    exact e.trans (mul_le_mul_of_nonneg_left (a.later_weak p s t hx hi c hc) (by positivity))
  · exact mul_nonneg (by positivity) (sum_nonneg fun j _ => a.debt_nonneg p s t i j x)

theorem weak_rate {i : Fin r} (hi : i ∈ s) :
    mean p (fun x => flag (a.weak p s t i (a.index t i x) x)) ≤
      16 / 2^12 + a.deficit p s i + price l * mean p (a.rowDebt p s t i) +
      mean p (a.hit p s t i) := by
  refine le_trans ?_ (add_le_add (a.rich_rate p s t hi) le_rfl)
  rw [← mean_add]
  refine mean_mono fun x _ => ?_
  by_cases h : a.rich p s t i x (a.digit i x)
  · rw [show flag (a.rich p s t i x (a.digit i x)) = 1 by simp only [flag,ite_eq_left h]]
    exact (flag_le_one _).trans (le_add_of_nonneg_right (flag_nonneg _))
  · have e : a.pick (a.coins x) i ∈ a.rare p s t i x ↔
        a.weak p s t i (a.index t i x) x := by
      rw [rare, ite_eq_right h, bins, mem_filter, and_iff_right (mem_univ _)]
      rfl
    rw [hit, e, show flag (a.rich p s t i x (a.digit i x)) = 0 from ite_eq_right h, zero_add]

/-- Conditional surprise of the sampled letter given the full view and row prefix. -/
@[expose] def target (i : Fin r) (x : Ω) :=
  info p (a.row i) (a.fullView s t i) (a.index t i x) x

/-- All three losses are measured under the conditioned law. -/
theorem row_gain {i : Fin r} (hi : i ∈ s) :
    368 * (1 - (16 / 2^12 + a.deficit p s i + price l * mean p (a.rowDebt p s t i)
      + mean p (a.hit p s t i)) - (16 / 2^12 + a.deficit p s i + mean p (a.rowRisk p s t i))
      - mean p (a.rowRisk p s t i)) ≤ mean p (a.target p s t i) := by
  have h := mean_mono (p := p) (fun x hx => a.letter_gain p s t hx i (a.index t i x))
  rw [mean_scale, mean_sub, mean_sub, mean_sub, mean_const] at h
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub
    (sub_le_sub (sub_le_sub_left (a.weak_rate p s t hi) _) (a.jump_rate p s t hi))
    le_rfl) (by norm_num)) h

end PolylogExtractors.Stagger.Draw

end

/-! ## Recovering previous observations from the prediction records -/

section

namespace PolylogExtractors.Stagger.Draw
open Finset Info
open Classical

variable {Ω : Type} {r l M d : ℕ} (a : Draw Ω r l M d)
  (s : Finset (Fin r)) (t : Fin M)

/-- The coins and high offsets that specify all starts. -/
@[expose] def allStarts := join a.coins a.high
/-- All previous sampled columns together with the walk coins and coarse offsets. -/
@[expose] def history := join (a.previous t) a.allStarts

/-- The array restricted to the rows outside `s`. -/
@[expose] def outside := select sᶜ a.array
/-- Previously sampled letters restricted to the retained rows. -/
@[expose] def old := select s (fun x i u => a.previous t x u i)
/-- Discarded rows, earlier retained letters and the retained rows' offset information. -/
@[expose] def initial := join (a.outside s) (join (a.old s t) (a.starts s))

/-- For the target letter of row i the predictor has its own prefix as well. -/
@[expose] def known (i : Fin r) :=
  join (visible (fun x j => j < a.index t i x) (a.row i)) (a.fullView s t i)

theorem earlier_index (u : Fin t.val) (i : Fin r) (x : Ω) :
    a.index ⟨u.val,u.isLt.trans t.isLt⟩ i x < a.index t i x :=
  location_mono _ _ (show (⟨u.val,u.isLt.trans t.isLt⟩ : Fin M) < t from u.isLt)

theorem recover_slot {x y : Ω} {i : Fin r} (hi : i ∈ s)
    (e : a.known s t i x = a.known s t i y)
    (j : Fin r) (k : Slot l M) (h : a.mask s t x j k)
    (ho : j = i → k < a.index t i x) : a.array x j k = a.array y j k := by
  have h0 := e
  simp only [known,fullView,context,join_eq] at h0
  have es : a.starts s x = a.starts s y := h0.2.2
  have em := a.mask_known s t ((join_eq a.coins (a.kept s) x y).mp es).2
  have eb : a.back s t i x = a.back s t i y := h0.2.1
  obtain ⟨early,late⟩ := (backdrop_eq _ _ _ _ _).mp eb
  rcases lt_trichotomy j i with hji|hji|hji
  · have v := early j hji
    exact (visible_eq (a.row j) (D := fun z => a.mask s t z j)
      (congrFun em j)).mp v k h
  · subst j
    have hidx := a.index_known s t hi es
    exact (visible_eq (a.row i) (D := fun z k => k < a.index t i z)
      (show (fun k => k < a.index t i x) = (fun k => k < a.index t i y) by rw [hidx])).mp
        h0.1 k (ho rfl)
  · exact congrFun (late j hji) k

theorem recover_initial {i : Fin r} (hi : i ∈ s) :
    Gives (a.known s t i)
      (join (select (s.filter (· < i)) (a.column t)) (a.initial s t)) := by
  intro x y e
  have es : a.starts s x = a.starts s y := by
    have h0 := e
    simp only [known,fullView,context,join_eq] at h0
    exact h0.2.2
  simp only [initial, outside, old, join_eq, select_eq]
  refine ⟨?_,?_,?_,es⟩
  · intro j hj
    obtain ⟨hs,hji⟩ := mem_filter.mp hj
    rw [column, column, ← a.index_known s t hs es]
    exact a.recover_slot s t hi e _ _ (a.mask_target s t x j) (fun h => (hji.ne h).elim)
  · intro j hj
    have hn := mem_compl.mp hj
    exact funext fun k => a.recover_slot s t hi e j k (Or.inl hn)
      (fun h => (hn (h.symm ▸ hi)).elim)
  · intro j hj
    funext u
    let w : Fin M := ⟨u.val,u.isLt.trans t.isLt⟩
    change a.array x j (a.index w j x) = a.array y j (a.index w j y)
    rw [← a.index_known s w hj es]
    apply a.recover_slot s t hi e
    · exact Or.inr (lt_trans (a.earlier_index t u j x) (location_lt _ _ _))
    · rintro rfl
      exact a.earlier_index t u _ x

theorem recover_history : Gives (join a.high (a.initial s t)) (a.history t) := by
  intro x y e
  have hc : a.high x = a.high y := congrArg Prod.fst e
  have ei : a.initial s t x = a.initial s t y := congrArg Prod.snd e
  have es : a.starts s x = a.starts s y := congrArg Prod.snd (congrArg Prod.snd ei)
  have hl : a.coins x = a.coins y := congrArg Prod.fst es
  rw [history, join_eq, allStarts, join_eq]
  refine ⟨?_,hl,hc⟩
  funext u j
  by_cases h : j ∈ s
  · have eo : a.old s t x = a.old s t y := congrArg Prod.fst (congrArg Prod.snd ei)
    exact congrFun (congrFun eo ⟨j,h⟩) u
  · have ey : a.outside s x = a.outside s y := congrArg Prod.fst ei
    have he : a.array x j = a.array y j := congrFun ey ⟨j,mem_compl.mpr h⟩
    simp only [previous, column, index, hc, hl, he]

theorem data_recovers :
    Gives (join a.array (a.starts s)) (join (select s (a.column t)) (a.initial s t)) := by
  intro x y e
  have ⟨hx,hs⟩ := (join_eq _ _ _ _).mp e
  simp only [initial, outside, old, join_eq, select_eq]
  refine ⟨?_,?_,?_,hs⟩
  · exact fun j hj => by simp only [column,hx,a.index_known s t hj hs]
  · exact fun j _ => congrFun hx j
  · intro j hj
    funext u
    simp only [previous,column,hx,a.index_known s _ hj hs]

end PolylogExtractors.Stagger.Draw

end

/-! ## The entropy of the target column bounds the predictor total -/

section

namespace PolylogExtractors.Stagger.Draw
open ApproximateDuality Finset Info
open Classical

variable {Ω : Type} [Fintype Ω] {r l M d : ℕ} (a : Draw Ω r l M d)
  (p : Law Ω) (s : Finset (Fin r)) (t : Fin M)

theorem targets_le :
    ∑ i ∈ s, mean p (a.target p s t i) ≤
      givenH p (select s (a.column t)) (a.initial s t) := by
  rw [chain]
  refine sum_le_sum fun i hi => ?_
  have hu : Gives (a.fullView s t i) (a.index t i) :=
    Gives.right.trans (a.index_known s t hi)
  have hs : givenH p (fun x => a.column t x i) (a.known s t i) = mean p (a.target p s t i) :=
    index_entropy p (a.row i) _ hu
  rw [← hs]
  exact cond_decreases p _ (a.recover_initial s t hi)

omit [Fintype Ω] in
theorem starts_known : Gives a.allStarts (a.starts s) := by
  intro x y e
  obtain ⟨hl,hc⟩ := (join_eq _ _ _ _).mp e
  exact Prod.ext hl ((a.kept_eq s x y).mpr fun i _ => congrFun hc i)

theorem hidden_starts :
    givenH p (select s (a.column t)) (a.initial s t) ≤
      givenH p (a.column t) (a.history t) + (ent p a.array - givenH p a.array a.allStarts) := by
  let Y := select s (a.column t)
  let W := a.initial s t
  have hu : givenH p Y (join a.high W) ≤ givenH p (a.column t) (a.history t) := by
    refine (cond_decreases p Y (a.recover_history s t)).trans ?_
    exact cond_det p fun _ _ e => (select_eq _ _ _ _).mpr fun j _ =>
      congrFun (congrArg Prod.fst e) j
  have he : givenH p Y W - givenH p Y (join a.high W) ≤
      givenH p a.array (a.starts s) - givenH p a.array (join a.high (a.starts s)) := by
    rw [cond_switch, cond_switch p a.array a.high]
    have h : Gives W (a.starts s) := fun _ _ e => congrArg Prod.snd (congrArg Prod.snd e)
    exact sub_le_sub (cond_decreases p _ h) (cond_decreases p _ (a.data_recovers s t))
  have hl : givenH p a.array a.allStarts ≤ givenH p a.array (join a.high (a.starts s)) :=
    cond_decreases p _ (Gives.right.pair (a.starts_known s))
  change givenH p Y W ≤ _
  linarith only [hu, he, hl, cond_upper p a.array (a.starts s)]

theorem column_bound {B H : ℝ} (hc : givenH p (a.column t) (a.history t) ≤ H)
    (hi : ent p a.array - givenH p a.array a.allStarts ≤ B) :
    ∑ i ∈ s, mean p (a.target p s t i) ≤ H+B :=
  (a.targets_le p s t).trans ((a.hidden_starts p s t).trans (add_le_add hc hi))

end PolylogExtractors.Stagger.Draw

end

/-! ## The entropy and sampler inequalities after conditioning -/

section

namespace PolylogExtractors.Stagger
open ApproximateDuality Finset Info
open Classical

/-- The allowed entropy loss on conditioning. -/
@[expose] def allowance (r : ℕ) : ℝ := (r:ℝ) / 2^32

/-- The array's initial entropy deficit. -/
@[expose] def shortfall (r l M : ℕ) : ℝ := (volume r l M:ℝ) / 2^64

namespace Draw

variable {Ω : Type} [Fintype Ω] {r l M d : ℕ} (a : Draw Ω r l M d)
  (p : Law Ω)

/-- Sparse hits are counted before discarding any of the rows. -/
@[expose] def visits (U : Ω → Fin r → Finset (LowPart l)) (x : Ω) : ℕ :=
  ∑ i, if a.pick (a.coins x) i ∈ U x i then 1 else 0

/-- The four properties used in the exceptional law. -/
structure Healthy : Prop where
  input : (volume r l M:ℝ) - givenH p a.array a.allStarts ≤ shortfall r l M + allowance r
  info : ent p a.array - givenH p a.array a.allStarts ≤ allowance r
  coarse : (12:ℝ)*r - allowance r ≤ givenH p a.high a.side
  sparse : ∀ U : Ω → Fin r → Finset (LowPart l),
    Gives (join a.array a.high) U → (∀ x i, 2^36 * (U x i).card ≤ 2^l) →
    mean p (fun x => flag (r ≤ 16 * a.visits U x)) ≤ 1/64

variable (s : Finset (Fin r)) (t : Fin M)

theorem choose_rows (h : a.Healthy p) :
    ∃ S : Finset (Fin r), 3*r ≤ 4*S.card ∧
      ∑ i ∈ S, a.deficit p S i ≤ 4*allowance r := by
  have he : (12:ℝ)*Fintype.card (Fin r) - (1/2^30)*Fintype.card (Fin r)/4 ≤
      givenH p a.high a.side := by
    rw [Fintype.card_fin]
    exact le_trans (by unfold allowance; linarith) h.coarse
  obtain ⟨S,hS,hc⟩ := select_good p a.high a.side high_card (by norm_num : (0:ℝ) < 1/2^30) he
  rw [Fintype.card_fin] at hS
  refine ⟨S,hS,?_⟩
  have hu : (S.card:ℝ) ≤ r := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin _)
  calc
    _ ≤ ∑ _i ∈ S, (1:ℝ)/2^30 := by
      refine sum_le_sum fun i hi => ?_
      have u : 12 - 1/2^30 ≤ givenH p (a.digit i) (a.hidden S i) := hc i hi
      unfold deficit
      linarith only [u]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, allowance]
      linarith only [hu]

theorem rare_all : Gives (join a.array a.high) (fun x i => a.rare p s t i x) := by
  intro x y e
  obtain ⟨hx,hc⟩ := (join_eq _ _ _ _).mp e
  funext i
  have hv : join a.array (a.kept (s.erase i)) x = join a.array (a.kept (s.erase i)) y :=
    Prod.ext hx ((a.kept_eq _ _ _).mpr fun j _ => congrFun hc j)
  have hd : a.digit i x = a.digit i y := congrFun hc i
  have hb : a.bins p s t i x (a.digit i x) = a.bins p s t i y (a.digit i y) := by
    rw [hd,a.bins_known p s t i hv]
  change a.rare p s t i x = a.rare p s t i y
  unfold rare rich
  rw [hb]

theorem hits_total (h : a.Healthy p) :
    (∑ i ∈ s, mean p (a.hit p s t i)) ≤ 5 * r / 64 := by
  let U := fun x i => a.rare p s t i x
  have ht := h.sparse U (a.rare_all p s t) (fun x i => a.rare_small p s t i x)
  have clip (x : Ω) : (∑ i, a.hit p s t i x) ≤
      (r:ℝ)/16 + r * flag (r ≤ 16 * a.visits U x) := by
    have e : ∑ i, a.hit p s t i x = (a.visits U x:ℝ) := by
      simp only [hit, flag, visits, U, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
      refine sum_congr rfl fun j _ => ?_
      by_cases he : a.pick (a.coins x) j ∈ a.rare p s t j x <;> simp only [he, ite_true, ite_false]
    rw [e, flag]
    split
    · have h0 : a.visits U x ≤ r := by
        unfold visits
        rw [← card_filter]
        exact (card_le_univ _).trans_eq (Fintype.card_fin _)
      have h1 : (a.visits U x:ℝ) ≤ r := by exact_mod_cast h0
      rw [mul_one]
      exact h1.trans (le_add_of_nonneg_left (by positivity))
    · rename_i u
      have h1 : (16:ℝ) * a.visits U x ≤ r := by exact_mod_cast (lt_of_not_ge u).le
      rw [mul_zero, add_zero]
      linarith only [h1]
  have u : (∑ i ∈ s, mean p (a.hit p s t i)) ≤ ∑ i, mean p (a.hit p s t i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (flag_nonneg _)
  rw [← mean_sum p univ] at u
  have v := mean_mono (p := p) (fun x _ => clip x)
  rw [mean_add, mean_const, mean_scale] at v
  linarith only [u, v, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) r)]

end Draw
end PolylogExtractors.Stagger

end

/-! ## A low-entropy column contradicts the prediction budgets -/

section

namespace PolylogExtractors.Stagger.Draw
open ApproximateDuality Finset Info

variable {Ω : Type} [Fintype Ω] {r l M d : ℕ} (a : Draw Ω r l M d)
  (p : Law Ω) (t : Fin M)

private theorem shortfall_price (r : ℕ) (hm : M ≤ 2*(4096*2^l)) :
    price l * shortfall r l M ≤ (r:ℝ)/32 := by
  have h' : ((M + 4096*2^l:ℕ):ℝ) ≤ 3*(4096*(2:ℝ)^l) := by
    exact_mod_cast (show M + 4096*2^l ≤ 3*(4096*2^l) by omega)
  have e : shortfall r l M ≤ (r:ℝ) * (3*(4096*2^l)*512) / 2^64 := by
    unfold shortfall volume
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' (by norm_num))
        (Nat.cast_nonneg _)) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left e (by unfold price; positivity : 0 ≤ price l)) ?_
  unfold price
  have hp : 0 < (2:ℝ)^l := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hp.le]

private theorem debt_price {T : ℝ} (hl : 36 ≤ l) (hm : M ≤ 2*(4096*2^l))
    (h : T ≤ shortfall r l M + 10*allowance r) :
    price l * T ≤ (r:ℝ)/32 + 10*allowance r := by
  have hc : price l ≤ 1 := (div_le_one (by positivity : 0 < (2:ℝ)^l)).mpr
    (pow_le_pow_right₀ (by norm_num) hl)
  refine (mul_le_mul_of_nonneg_left h (by unfold price; positivity : 0 ≤ price l)).trans ?_
  rw [mul_add]
  exact add_le_add (shortfall_price r hm)
    (mul_le_of_le_one_left (by unfold allowance; positivity) hc)

theorem impossible (hr : 0 < r) (hl : 36 ≤ l) (hm : M ≤ 2*(4096*2^l))
    (h : a.Healthy p) (hc : givenH p (a.column t) (a.history t) ≤ 180*r) : False := by
  obtain ⟨s,hs,hd⟩ := a.choose_rows p h
  have u := cond_decreases p a.array (a.starts_known s)
  have hR := a.risk_total p s t hd ((sub_le_sub_left u _).trans h.info)
  have hD := a.debt_total p s t hR ((sub_le_sub_left u _).trans h.input)
  have cost := debt_price hl hm hD
  have visits := a.hits_total p s t h
  have htotal := sum_le_sum (s := s) (fun i hi => a.row_gain p s t hi)
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at htotal
  have top := a.column_bound p s t hc h.info
  have hs' : (3:ℝ)*r ≤ 4*(s.card:ℝ) := by exact_mod_cast hs
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  unfold allowance at hd hR cost top
  linarith only [htotal, top, visits, cost, hR, hd, hs', hr']

end PolylogExtractors.Stagger.Draw

end
