module

public import PETalk

public section
noncomputable section

/-! # Testing four independently chosen messages -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {n m a b ℓ : ℕ}

/-- A two-bit index. -/
abbrev Ticket := Word 1 × Word 1

theorem tickets : Fintype.card Ticket = 4 := by
  rw [Fintype.card_prod, TV.card]
  norm_num

variable {μ : Word m → WordPair n → ℝ} {ε : ℝ}

/-- Probability of guessing ticket i from the transcript when encoding its assigned message. -/
def wins (L : WordPair n → WordPair ℓ) (v : WordPair ℓ → Ticket)
    (w : Ticket → Word m) (μ : Word m → WordPair n → ℝ) (i : Ticket) : ℝ :=
  ∑ s, μ (w i) s * (if v (L s) = i then 1 else 0)

/-- No protocol can guess a uniformly selected index too well. The four
messages are arbitrary here, including repetitions. -/
theorem Private.win (h : Private μ ℓ ε) (hμ : ∀ z, Source (μ z) 0)
    (L : WordPair n → WordPair ℓ) (hL : Protocol ℓ ℓ L)
    (v : WordPair ℓ → Ticket) (w : Ticket → Word m) :
    ∑ i, wins L v w μ i ≤ 1 + 4*ε := by
  obtain ⟨q,hq,he⟩ := h L hL
  calc
    _ ≤ ∑ i, ((∑ t, q t * if v t = i then 1 else 0) + ε) := by
      apply sum_le_sum
      intro i _
      have hi := test_bound (hμ (w i)) hq L (fun t => if v t = i then 1 else 0)
        (fun t => by by_cases ht : v t = i <;> simp [ht])
      exact hi.trans (add_le_add le_rfl (he _))
    _ = _ := by
      rw [sum_add_distrib, sum_comm, sum_const, card_univ, tickets]
      simp [hq.2.1]

/-- In any row, a wrong ticket is unlikely to hit a short list. -/
theorem rival (A : WordPair n → Finset (Word m)) {c : ℝ}
    (hA : ∀ s, ((A s).card : ℝ) / 2^m ≤ c)
    (hμ : ∀ z, Source (μ z) 0)
    (i j : Ticket) (hne : j ≠ i) :
    avg (fun w : Ticket → Word m =>
      ∑ s, μ (w i) s * if w j ∈ A s then 1 else 0) ≤ c := by
  have two := eval_two (Ne.symm hne) (fun z z' : Word m =>
    ∑ s, μ z s * if z' ∈ A s then 1 else 0)
  rw [Subsingleton.elim (fun i j : Ticket => propDecidable (i = j))
    (inferInstance : DecidableEq Ticket)] at two
  refine two.le.trans ?_
  apply Avg.le
  intro z
  rw [Avg.sum]
  calc
    _ ≤ ∑ s, μ z s * c := by
      apply sum_le_sum
      intro s _
      rw [Avg.cmul, avg_hit]
      exact mul_le_mul_of_nonneg_left (hA s) ((hμ z).1 s)
    _ = c := by rw [← sum_mul, (hμ z).2.1, one_mul]

/-- If the protocol identifies a ticket whenever no rival is listed, privacy bounds
    the uniform cap on the list fractions from below. -/
theorem Private.list_size (h : Private μ ℓ ε) (hμ : ∀ z, Source (μ z) 0)
    (A : WordPair n → Finset (Word m)) {c : ℝ}
    (hA : ∀ s, ((A s).card : ℝ) / 2^m ≤ c)
    (play : ∀ w : Ticket → Word m,
      ∃ (L : WordPair n → WordPair ℓ) (v : WordPair ℓ → Ticket), Protocol ℓ ℓ L ∧
      ∀ i s, 0 < μ (w i) s → (∀ j, j ≠ i → w j ∉ A s) → v (L s) = i) :
    3 ≤ 4*ε + 12*c := by
  let rivals := fun (w : Ticket → Word m) (i j : Ticket) =>
    ∑ s, μ (w i) s * if w j ∈ A s then 1 else 0
  let bad := fun (w : Ticket → Word m) =>
    ∑ i, ∑ j ∈ univ.erase i, rivals w i j
  have cap : avg bad ≤ 12*c := by
    unfold bad
    rw [Avg.sum]
    calc
      _ ≤ ∑ i : Ticket, ∑ _j ∈ univ.erase i, c := by
        apply sum_le_sum
        intro i _
        rw [Avg.sum]
        exact sum_le_sum fun j hj => rival A hA hμ i j (mem_erase.mp hj).1
      _ = _ := by
        simp [card_erase_of_mem]
        ring
  obtain ⟨w,hw⟩ := Avg.below bad
  obtain ⟨L,v,hL,hv⟩ := play w
  have both : (4:ℝ) ≤ ∑ i, wins L v w μ i + bad w := by
    unfold bad
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i : Ticket, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        unfold wins rivals
        rw [sum_comm (s := univ.erase i), ← sum_add_distrib]
        apply le_trans (hμ (w i)).2.1.symm.le
        apply sum_le_sum
        intro s _
        have hs := (hμ (w i)).1 s
        have pos (j : Ticket) : 0 ≤ μ (w i) s * (if w j ∈ A s then 1 else 0) := by
          split <;> simp [hs]
        by_cases eq : v (L s) = i
        · rw [ite_eq_left eq, mul_one]
          exact le_add_of_nonneg_right (sum_nonneg fun j _ => pos j)
        rw [ite_eq_right eq, mul_zero, zero_add]
        rcases hs.eq_or_lt with h0|h0
        · rw [← h0]
          simp
        have key : ¬ ∀ j, j ≠ i → w j ∉ A s := fun a => eq (hv i s h0 a)
        push Not at key
        obtain ⟨j,hj,hj'⟩ := key
        simpa only [ite_eq_left hj', mul_one] using
          (single_le_sum (s := univ.erase i) (fun j _ => pos j)
            (mem_erase.mpr ⟨hj,mem_univ _⟩))
  have score := h.win hμ L hL v w
  linarith only [score, both, hw, cap]

end PolylogExtractors.SplitState

end

/-! ## Lists of messages compatible with a state -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {n m a b ℓ : ℕ}

/-- List decoder outputs on states indexed by `I`, using zero for rejections.
    The list has at most `|I|` distinct entries. -/
def options (D : Decoder n m) {I : Type} [Fintype I] (s : I → WordPair n) :
    Finset (Word m) := univ.image fun i => (D (s i)).getD 0

theorem possible {D : Decoder n m} {I : Type} [Fintype I] {s : I → WordPair n}
    {z : Word m} {i : I} (h : D (s i) = some z) : z ∈ options D s := by
  exact mem_image.mpr ⟨i,mem_univ _, by simp [h]⟩

theorem size_options (D : Decoder n m) {I : Type} [Fintype I] (s : I → WordPair n) :
    (options D s).card ≤ Fintype.card I :=
  card_image_le.trans (le_of_eq card_univ)

/-- For each prefix the `2^(n-ℓ)` completions yield at most that many distinct outputs. -/
theorem split_lists (D : Decoder n m) (hl : ℓ ≤ n) :
    ∃ (g : Word n → Word ℓ) (A : Word n → Word ℓ → Finset (Word m)),
      (∀ x b, (A x b).card ≤ 2^(n-ℓ)) ∧
      ∀ (s : WordPair n) z, D s = some z → z ∈ A s.1 (g s.2) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
  let e : Word ℓ × Word a ≃ Word (ℓ+a) := Fin.appendEquiv ℓ a
  refine ⟨fun y => (e.symm y).1, fun x i => options D (fun j => (x,e (i,j))), ?_, ?_⟩
  · intro x b
    rw [Nat.add_sub_cancel_left, ← TV.card]
    exact size_options _ _
  · intro s z h
    apply possible (i := (e.symm s.2).2)
    exact (show D (s.1, e ((e.symm s.2).1, (e.symm s.2).2)) = some z by
      simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using h)

/-- Pick a ticket for a message in A, defaulting to zero if necessary. -/
def pick (w : Ticket → Word m) (A : Finset (Word m)) : Ticket :=
  if h : ∃ i, w i ∈ A then Classical.choose h else 0

theorem pick_only {w : Ticket → Word m} {A : Finset (Word m)} {i : Ticket}
    (hi : w i ∈ A) (h : ∀ j, j ≠ i → w j ∉ A) : pick w A = i := by
  have hh : ∃ j, w j ∈ A := ⟨i,hi⟩
  rw [pick, dite_eq_left hh]
  by_contra hne
  exact h _ hne (Classical.choose_spec hh)

variable {μ : Word m → WordPair n → ℝ} {ε : ℝ}

/-- For `ℓ ≤ n`, the number of completions per prefix divided by the message space size. -/
@[expose] def beta (n m ℓ : ℕ) : ℝ := 2^n / (2^m * 2^ℓ)

theorem beta_eq (hl : ℓ ≤ n) :
    beta n m ℓ = 2^(n-ℓ) / (2:ℝ)^m := by
  unfold beta
  conv => lhs; rw [← Nat.sub_add_cancel hl, pow_add]
  field_simp

theorem Private.two_bits (h : Private μ ℓ ε) (hμ : ∀ z, Source (μ z) 0)
    (D : Decoder n m) (ok : ∀ z s, 0 < μ z s → D s = some z)
    (hl : ℓ ≤ n) (ht : 2 ≤ ℓ) :
    3 ≤ 4*ε + 12 * beta n m ℓ := by
  obtain ⟨g,A,ha,hs⟩ := split_lists D hl
  have cap : Fintype.card Ticket ≤ Fintype.card (Word ℓ) := by
    rw [TV.card, tickets]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) ht
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le cap
  refine h.list_size hμ (fun s => A s.1 (g s.2)) (fun s => ?_) (fun w => ?_)
  · rw [beta_eq hl]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ha s.1 (g s.2)) (by positivity)
  · let f := fun u x => ι (pick w (A x u))
    refine ⟨_,fun t => Function.invFun ι t.1, .respond g f, ?_⟩
    intro i s hpos unique
    change Function.invFun ι (ι (pick w (A s.1 (g s.2)))) = i
    rw [Function.leftInverse_invFun ι.injective]
    exact pick_only (hs s _ (ok _ _ hpos)) unique

/-- With one bit per side each party sends its half of a guess. -/
theorem Private.one_bit (h : Private μ 1 ε) (hμ : ∀ z, Source (μ z) 0)
    (D : Decoder n m) (ok : ∀ z s, 0 < μ z s → D s = some z) :
    3 ≤ 4*ε + 12 * (4 * beta n m 1) := by
  let A := fun x : Word n => options D (fun y => (x,y))
  let B := fun y : Word n => options D (fun x => (x,y))
  refine h.list_size hμ (fun s => A s.1 ∪ B s.2) (fun s => ?_) (fun w => ?_)
  · have ha : (A s.1 ∪ B s.2).card ≤ 2^n + 2^n := by
      rw [← TV.card]
      exact (card_union_le _ _).trans (Nat.add_le_add (size_options D _) (size_options D _))
    calc
      _ ≤ ((2:ℝ)^n + 2^n)/2^m := div_le_div_of_nonneg_right
        (by exact_mod_cast ha) (by positivity)
      _ = _ := by unfold beta; rw [pow_one]; ring
  · let f := fun (_ : Word 1) x => (pick w (A x)).1
    let g := fun y => (pick w (B y)).2
    refine ⟨_,id,.respond g f,?_⟩
    intro i s hpos unique
    have ha : w i ∈ A s.1 := possible (s := fun y => (s.1,y)) (i := s.2) (ok _ _ hpos)
    have hb : w i ∈ B s.2 := possible (s := fun x => (x,s.2)) (i := s.1) (ok _ _ hpos)
    have a := pick_only ha (fun j hj h' => unique j hj (mem_union.mpr (.inl h')))
    have b := pick_only hb (fun j hj h' => unique j hj (mem_union.mpr (.inr h')))
    change ((pick w (A s.1)).1, (pick w (B s.2)).2) = i
    rw [a,b]

end PolylogExtractors.SplitState

end

/-! ## An event test in the high accuracy range -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {n m a b ℓ : ℕ}

variable {μ : Word m → WordPair n → ℝ} {ε : ℝ}

/-- For two probability laws, a signed test has twice the difference of event masses. -/
theorem event_iff_score {X : Type} [Fintype X] {p q : X → ℝ}
    (hp : Source p 0) (hq : Source q 0) (P : X → Prop) (ε : ℝ) :
    (∑ x, p x * (if P x then 1 else 0)) ≤ (∑ x, q x * (if P x then 1 else 0)) + 2*ε ↔
      ∑ x, (p x - q x) * sign (P x) ≤ 4*ε := by
  have eq (x : X) : (p x - q x) * sign (P x) =
      2*(p x*(if P x then 1 else 0)) - 2*(q x*(if P x then 1 else 0)) - (p x - q x) := by
    by_cases h : P x <;> simp [sign,h]
    ring
  simp only [eq, sum_sub_distrib, ← mul_sum, hp.2.1, hq.2.1]
  constructor <;> intro h <;> linarith only [h]

/-- Compare a common event on a state and a label. -/
theorem Private.event (h : Private μ ℓ ε) (hl : 1 ≤ ℓ)
    (hμ : ∀ z, Source (μ z) 0) (z z' : Word m)
    (g : Word n → Word ℓ) (P : Word n → Word ℓ → Prop) :
    ∑ s : WordPair n, μ z s * (if P s.1 (g s.2) then 1 else 0) ≤
      (∑ s : WordPair n, μ z' s * (if P s.1 (g s.2) then 1 else 0)) + 2*ε :=
  (event_iff_score (hμ z) (hμ z') (fun s => P s.1 (g s.2)) ε).mpr (h.test hl z z' g P)

/-- Compare the list of possible messages against one fixed message law. -/
theorem Private.coarse (h : Private μ ℓ ε) (hμ : ∀ z, Source (μ z) 0)
    (D : Decoder n m) (ok : ∀ z s, 0 < μ z s → D s = some z)
    (hl : 1 ≤ ℓ) (hn : ℓ ≤ n) :
    1 - 2*ε ≤ beta n m ℓ := by
  obtain ⟨g,A,ha,hs⟩ := split_lists D hn
  let count := fun z => ∑ s : WordPair n, μ 0 s * (if z ∈ A s.1 (g s.2) then 1 else 0)
  have low (z : Word m) : 1 - 2*ε ≤ count z := by
    let P := fun x i => z ∈ A x i
    have r := h.event hl hμ z 0 g P
    refine sub_le_iff_le_add.mpr (le_trans ?_ (r.trans_eq ?_))
    · refine le_trans (hμ z).2.1.symm.le (sum_le_sum fun s _ => ?_)
      rcases ((hμ z).1 s).eq_or_lt with e|e
      · rw [← e, zero_mul]
      · rw [ite_eq_left (show P s.1 (g s.2) from hs s z (ok z s e)), mul_one]
    unfold count
    refine congrArg (· + 2*ε) (sum_congr rfl fun s _ => ?_)
    by_cases e : z ∈ A s.1 (g s.2) <;> simp [P,e]
  apply le_trans (Avg.ge low)
  unfold count
  rw [Avg.sum, beta_eq hn]
  calc
    _ ≤ ∑ s, μ 0 s * ((2:ℝ)^(n-ℓ)/2^m) := by
      apply sum_le_sum
      intro s _
      rw [Avg.cmul, avg_hit]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (by exact_mod_cast ha s.1 (g s.2)) (by positivity)) ((hμ 0).1 _)
    _ = _ := by rw [← sum_mul, (hμ 0).2.1, one_mul]

/-- Scale when only one half unit of error is requested. -/
theorem Private.half (h : Private μ ℓ ε) (hμ : ∀ z, Source (μ z) 0)
    (D : Decoder n m) (ok : ∀ z s, 0 < μ z s → D s = some z)
    (hl : 1 ≤ ℓ) (hn : ℓ ≤ n) (he : ε ≤ 1/2) : 1 ≤ 48 * beta n m ℓ := by
  rcases hl.eq_or_lt with h1|h2
  · subst ℓ
    linarith only [h.one_bit hμ D ok, he]
  · linarith only [h.two_bits hμ D ok hn h2, he]

end PolylogExtractors.SplitState

end

/-! ## Paying the row sizes with one reference marginal -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {n m a b ℓ : ℕ}

variable {μ : Word m → WordPair n → ℝ} {ε : ℝ}

/-- Marginal mass of first share x when encoding message z. -/
@[expose] def row (μ : Word m → WordPair n → ℝ) (z : Word m) (x : Word n) : ℝ :=
  ∑ y, μ z (x,y)

/-- Number of second shares occurring with positive probability alongside x for message z. -/
@[expose] def occ (μ : Word m → WordPair n → ℝ) (z : Word m) (x : Word n) : ℝ :=
  ((univ.filter fun y => 0 < μ z (x,y)).card : ℝ)

/-- Common mass of row x under the encodings of z and the zero message. -/
@[expose] def overlap (μ : Word m → WordPair n → ℝ) (z : Word m) (x : Word n) : ℝ :=
  min (row μ z x) (row μ 0 x)

theorem row_pos (hμ : ∀ z, Source (μ z) 0) (z : Word m) (x : Word n) :
    0 ≤ row μ z x := sum_nonneg fun _ _ => (hμ z).1 _

theorem row_total (hμ : ∀ z, Source (μ z) 0) (z : Word m) :
    ∑ x, row μ z x = 1 := by
  simpa only [row, Fintype.sum_prod_type] using (hμ z).2.1

theorem overlap_pos (hμ : ∀ z, Source (μ z) 0) (z : Word m) (x : Word n) :
    0 ≤ overlap μ z x := le_min (row_pos hμ _ _) (row_pos hμ _ _)

/-- Each first marginal shares mass at least `1−2ε` with the reference marginal. -/
theorem overlap_of_event (hμ : ∀ z, Source (μ z) 0) (z : Word m)
    (test : ∀ P : Word n → Prop,
      ∑ s, μ z s * (if P s.1 then 1 else 0) ≤
        (∑ s, μ 0 s * (if P s.1 then 1 else 0)) + 2*ε) :
    1 - 2*ε ≤ ∑ x, overlap μ z x := by
  let u := fun x => @ite ℝ (row μ 0 x ≤ row μ z x) (propDecidable _) 1 0
  have event := test (fun x => row μ 0 x ≤ row μ z x)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at event
  change (∑ x, ∑ y, μ z (x,y) * u x) ≤ (∑ x, ∑ y, μ 0 (x,y) * u x) + 2*ε at event
  simp only [← sum_mul] at event
  change ∑ x, row μ z x * u x ≤ (∑ x, row μ 0 x * u x) + 2*ε at event
  have eq (x : Word n) : overlap μ z x = row μ z x - row μ z x * u x + row μ 0 x * u x := by
    by_cases hx : row μ 0 x ≤ row μ z x
    · simp [overlap, u, hx]
    · simp [overlap, min_eq_left (le_of_not_ge hx), u, hx]
  simp only [eq, sum_add_distrib, sum_sub_distrib, row_total hμ]
  linarith only [event]

theorem Private.overlap_mass (h : Private μ ℓ ε) (hμ : ∀ z, Source (μ z) 0)
    (hl : 1 ≤ ℓ) (z : Word m) : 1 - 2*ε ≤ ∑ x, overlap μ z x :=
  overlap_of_event hμ z fun P => h.event hl hμ z 0 (fun _ => 0) (fun x _ => P x)

theorem row_count (D : Decoder n m) (ok : ∀ z s, 0 < μ z s → D s = some z)
    (x : Word n) : ∑ z, occ μ z x ≤ (2:ℝ)^n := by
  have eq (z : Word m) : occ μ z x =
      ∑ y, if 0 < μ z (x,y) then (1:ℝ) else 0 := by
    rw [← sum_filter]; simp [occ]
  simp only [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Word n, (1:ℝ) := by
      apply sum_le_sum
      intro y _
      calc
        _ ≤ ∑ z, if (D (x,y)).getD 0 = z then (1:ℝ) else 0 := by
          apply sum_le_sum
          intro z _
          by_cases h : 0 < μ z (x,y)
          · simp [ok z _ h, h]
          · rw [ite_eq_right h]; split <;> norm_num
        _ = _ := by simp
    _ = _ := by simp

/-- On average over the message the total cost of the overlap-weighted
row sizes is at most 2^n / 2^m. -/
theorem occ_bound (hμ : ∀ z, Source (μ z) 0)
    (D : Decoder n m) (ok : ∀ z s, 0 < μ z s → D s = some z) :
    avg (fun z => ∑ x, overlap μ z x * occ μ z x) ≤ (2:ℝ)^n / 2^m := by
  rw [avg, TV.card, Nat.cast_pow, Nat.cast_ofNat, sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ x, row μ 0 x * (2:ℝ)^n := by
      apply sum_le_sum
      intro x _
      calc
        _ ≤ ∑ z, row μ 0 x * occ μ z x := by
          apply sum_le_sum
          intro z _
          exact mul_le_mul_of_nonneg_right (min_le_right _ _)
            (show 0 ≤ occ μ z x from Nat.cast_nonneg _)
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (row_count D ok x) (row_pos hμ _ _)
    _ = _ := by rw [← sum_mul, row_total hμ, one_mul]

end PolylogExtractors.SplitState

end
