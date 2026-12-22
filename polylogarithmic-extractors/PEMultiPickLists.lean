module

public import PEMultiPickCount
public import PEMultiPickFirst

public section
noncomputable section

/-! # A mixed difference can be nonzero only on a light collection of words -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I J A X Y : Type} [Fintype X] [Fintype Y]

/-- Bit budget for word `i`, charging `B` bits per unit of `z i`. -/
@[expose] def bits (B : ℕ) (z : I → ℕ) (i : I) := B * z i

/-- Only words owning at least one forbidden empty position are tested. -/
@[expose] def jointLight (B : ℕ) (p : X → ℝ) (q : Y → ℝ)
    (f : X → I → A) (g : Y → I → A) (x : X) (y : Y)
    (U : Finset I) (z : I → ℕ) : Prop :=
  light p f (bits B z) (f x) U ∧ light q g (bits B z) (g y) U

/-- Truncated inclusion-exclusion on `L`, set to zero unless both sides are light. -/
@[expose] def capped (B : ℕ) (p : X → ℝ) (q : Y → ℝ)
    (f : X → I → A) (g : Y → I → A) (x : X) (y : Y)
    (owner : J → I) (L : Finset J) (z : I → ℕ) : ℂ :=
  if jointLight B p q f g x y (L.image owner) z then truncation owner L z else 0

variable {B R : ℕ} {p : X → ℝ} {q : Y → ℝ} {f : X → I → A} {g : Y → I → A}
  {x : X} {y : Y} {owner : J → I} {L : Finset J} {z w : I → ℕ}

theorem capped_congr (hp : Source p 0) (hq : Source q 0)
    (h : ∀ i ∈ L.image owner, z i = w i) :
    capped B p q f g x y owner L z = capped B p q f g x y owner L w := by
  have he : ∀ i ∈ L.image owner, bits B z i = bits B w i :=
    fun i hi => congrArg (B * ·) (h i hi)
  have iff : jointLight B p q f g x y (L.image owner) z ↔
      jointLight B p q f g x y (L.image owner) w :=
    ⟨fun ht => ⟨ht.1.lower hp (fun i hi => (he i hi).ge),
      ht.2.lower hq (fun i hi => (he i hi).ge)⟩,
     fun ht => ⟨ht.1.lower hp (fun i hi => (he i hi).le),
      ht.2.lower hq (fun i hi => (he i hi).le)⟩⟩
  rw [capped,capped,iff,truncation_congr owner h]

theorem capped_top (hp : Source p 0) (hq : Source q 0)
    (h : ∀ i, counts owner L i ≤ R) :
    capped B p q f g x y owner L (fun _ => R) = if L = ∅ then 1 else 0 := by
  rcases L.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · simp [capped,jointLight,light.empty hp,light.empty hq,truncation_empty]
  have he : L ≠ ∅ := (show L.Nonempty from ⟨j,hj⟩).ne_empty
  have hu := truncation_zero (z := fun _ => R) (mem_image_of_mem owner hj) (h _)
  simp [capped,he,hu]

variable [Fintype I]

/-- A missing word makes the two faces cancel, including the side conditions. -/
theorem mixed_active (hp : Source p 0) (hq : Source q 0)
    (hn : mixed (capped B p q f g x y owner L) z ≠ 0) :
    positiveSet z ⊆ L.image owner := by
  intro i hi
  by_contra h
  apply hn
  apply toggle_zero hi (fun U => capped B p q f g x y owner L (corner z U))
  intro U _
  refine capped_congr hp hq fun j hj => ?_
  have ne : j ≠ i := by rintro rfl; exact h hj
  simp [corner,ne]

theorem mixed_corner (hn : mixed (capped B p q f g x y owner L) z ≠ 0) :
    ∃ U ∈ (positiveSet z).powerset, jointLight B p q f g x y (L.image owner) (corner z U) ∧
      truncation owner L (corner z U) ≠ 0 := by
  by_contra! none
  apply hn
  refine sum_eq_zero fun U hu => ?_
  by_cases he : jointLight B p q f g x y (L.image owner) (corner z U)
  · rw [capped,ite_eq_left he,none U hu he,mul_zero]
  rw [capped,ite_eq_right he,mul_zero]

/-- Every positive coordinate is paid for by that many actual empty positions. -/
theorem mixed_counts (hp : Source p 0) (hq : Source q 0)
    (hn : mixed (capped B p q f g x y owner L) z ≠ 0) :
    z ≤ counts owner L := by
  obtain ⟨U,_,_,hu⟩ := mixed_corner hn
  intro i
  change z i ≤ counts owner L i
  apply le_of_not_gt
  intro hi
  have hm : i ∈ positiveSet z := mem_filter.mpr ⟨mem_univ _,by omega⟩
  apply hu
  exact truncation_zero (mixed_active hp hq hn hm)
    ((show counts owner L i ≤ z i - 1 by omega).trans (corner_ge z U i))

theorem mixed_light (hp : Source p 0) (hq : Source q 0)
    (hn : mixed (capped B p q f g x y owner L) z ≠ 0)
    {S : Finset I} (hs : S ⊆ positiveSet z) :
    jointLight B p q f g x y S (fun i => z i - 1) := by
  obtain ⟨U,_,he,_⟩ := mixed_corner hn
  have h := hs.trans (mixed_active hp hq hn)
  exact ⟨(he.1.mono h).lower hp (fun i _ => Nat.mul_le_mul_left B (corner_ge z U i)),
    (he.2.mono h).lower hq (fun i _ => Nat.mul_le_mul_left B (corner_ge z U i))⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## A nonzero term above the cutoff gives a batch of empty positions -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I J : Type} [Fintype I] {owner : J → I}
  {Q B : ℕ} {z : I → ℕ} {L S : Finset J}

theorem subbatch (hz : z ≤ counts owner L) (hq : Q ≤ bitSum z univ) :
    ∃ S ⊆ L, S.card = Q ∧ counts owner S ≤ z := by
  choose F hF hcard using fun i =>
    exists_subset_card_eq (show z i ≤ (L.filter fun j => owner j = i).card from hz i)
  let D := univ.biUnion F
  have hd : D ⊆ L := by
    intro j hj
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp (hF i hi)).1
  have he : counts owner D = z := by
    funext i
    have eq : (D.filter fun j => owner j = i) = F i := by
      ext j
      constructor
      · intro hj
        obtain ⟨hm,he⟩ := mem_filter.mp hj
        obtain ⟨k,_,hk⟩ := mem_biUnion.mp hm
        have hki := (mem_filter.mp (hF k hk)).2.symm.trans he
        exact hki ▸ hk
      intro hj
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hj⟩,(mem_filter.mp (hF i hj)).2⟩
    rw [counts,eq,hcard]
  rw [← he,counts_total] at hq
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq hq
  exact ⟨S,hs.trans hd,hc,(counts_mono owner hs).trans_eq he⟩

theorem image_active (hs : counts owner S ≤ z) :
    S.image owner ⊆ positiveSet z :=
  fun i hi => mem_filter.mpr ⟨mem_univ _,(counts_pos.mpr hi).trans_le (hs i)⟩

theorem record_bits (hs : counts owner S ≤ z) :
    B * (S.card - Fintype.card I) ≤ bitSum (bits B (fun i => z i - 1)) (S.image owner) := by
  let U := S.image owner
  have ht : S.card ≤ (∑ i ∈ U, (z i - 1)) + U.card := by
    calc
      _ = ∑ i ∈ U, counts owner S i := (counts_image owner S).symm
      _ ≤ ∑ i ∈ U, (z i - 1 + 1) :=
        sum_le_sum fun i _ => (hs i).trans (show z i ≤ z i - 1 + 1 by omega)
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  rw [bitSum,show (fun i => bits B (fun i => z i - 1) i) =
    (fun i => B * (z i - 1)) from rfl,← mul_sum]
  exact Nat.mul_le_mul_left _ (by
    have hu := card_le_univ U
    change S.card - Fintype.card I ≤ ∑ i ∈ U, (z i - 1)
    omega)

variable {A X Y : Type} [Zero A] [Fintype X] [Fintype Y]
  {p : X → ℝ} {q : Y → ℝ} {f : X → I → A} {g : Y → I → A} {x : X} {y : Y}

/-- The observed owner labels have mass at most (1+|I|)·2^(−B·max(0,|S|−|I|)). -/
@[expose] def thin (B : ℕ) (p : X → ℝ) (f : X → I → A)
    (x : X) (owner : J → I) (S : Finset J) : Prop :=
  marginalLaw p (fun t => excerpt (f t) (S.image owner)) (excerpt (f x) (S.image owner)) *
    (2:ℝ)^(B * (S.card - Fintype.card I)) ≤ 1 + (Fintype.card I : ℝ)

theorem thin_of_light (hp : Source p 0)
    (hl : light p f (bits B (fun i => z i - 1)) (f x) (S.image owner))
    (hs : counts owner S ≤ z) : thin B p f x owner S := by
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two
    (record_bits hs)) ?_) ((hl.atom hp).trans ?_)
  · exact sum_nonneg fun i _ => by split; exact hp.1 i; exact le_rfl
  · exact add_le_add le_rfl (by exact_mod_cast card_le_univ (S.image owner))

/-- Every record on a sublist of the batch specifies a small atom on either side. -/
theorem large_batch (hp : Source p 0) (hq : Source q 0)
    (hn : mixed (capped B p q f g x y owner L) z ≠ 0) (hz : Q ≤ bitSum z univ) :
    ∃ S ⊆ L, S.card = Q ∧ ∀ U ⊆ S, thin B p f x owner U ∧ thin B q g y owner U := by
  obtain ⟨S,hS,hc,hs⟩ := subbatch (mixed_counts hp hq hn) hz
  refine ⟨S,hS,hc,fun U hu => ?_⟩
  have h := (counts_mono owner hu).trans hs
  have he := mixed_light hp hq hn (image_active h)
  exact ⟨thin_of_light hp he.1 h,thin_of_light hq he.2 h⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## The low total degree part of the simultaneous zero test -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I J A X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

/-- Count vectors bounded by `R` per coordinate and `Q` in total. -/
@[expose] def lowBox (I : Type) [Fintype I] (R Q : ℕ) :=
  (box I R).filter fun z => bitSum z univ ≤ Q

/-- Excluding this batch guarantees that the degree cutoff is exact. -/
@[expose] def overflow [Zero A] (B Q : ℕ) (p : X → ℝ) (q : Y → ℝ)
    (f : X → I → A) (g : Y → I → A) (x : X) (y : Y) (owner : J → I) (L : Finset J) :=
  ∃ S ⊆ L, S.card = Q ∧ ∀ U ⊆ S, thin B p f x owner U ∧ thin B q g y owner U

variable {B Q R : ℕ} {p : X → ℝ} {q : Y → ℝ} {f : X → I → A} {g : Y → I → A}
  {x : X} {y : Y} {owner : J → I} {L : Finset J}

theorem mixed_low [Zero A] (hp : Source p 0) (hq : Source q 0)
    (h : ∀ i, counts owner L i ≤ R) (safe : ¬ overflow B Q p q f g x y owner L) :
    ∑ z ∈ lowBox I R Q, mixed (capped B p q f g x y owner L) z =
      if L = ∅ then 1 else 0 := by
  rw [← capped_top (B := B) (f := f) (g := g) (x := x) (y := y) hp hq h,
    ← mixed_sum (capped B p q f g x y owner L) R]
  refine sum_subset (filter_subset ..) fun z hz hn => ?_
  by_contra hne
  have hb : Q ≤ bitSum z univ := le_of_not_ge (fun e => hn (mem_filter.mpr ⟨hz,e⟩))
  exact safe (large_batch hp hq hne hb)

/-- Signed contribution of subset `S` at a jointly light corner respecting owner counts. -/
@[expose] def coeff (B : ℕ) (p : X → ℝ) (q : Y → ℝ)
    (f : X → I → A) (g : Y → I → A) (x : X) (y : Y) (owner : J → I)
    (L : Finset J) (z : I → ℕ) (U : Finset I) (S : Finset J) :=
  ((-1:ℂ)^U.card * ((-1:ℂ)^S.card * (if counts owner S ≤ corner z U then 1 else 0))) *
    (if jointLight B p q f g x y (L.image owner) (corner z U) then 1 else 0)

variable [Fintype J]

/-- Subsets of positions of size at most the degree cutoff `Q`. -/
@[expose] def small (J : Type) [Fintype J] (Q : ℕ) :=
  (univ : Finset (Finset J)).filter fun S => S.card ≤ Q

theorem coeff_corner {z : I → ℕ} (hz : bitSum z univ ≤ Q) (U : Finset I) :
    (-1:ℂ)^U.card * capped B p q f g x y owner L (corner z U) =
      ∑ S ∈ small J Q, coeff B p q f g x y owner L z U S * (if S ⊆ L then 1 else 0) := by
  have hu : bitSum (corner z U) univ ≤ Q :=
    (sum_le_sum (fun i _ => corner_le z U i)).trans hz
  by_cases he : jointLight B p q f g x y (L.image owner) (corner z U)
  · rw [capped,ite_eq_left he,truncation_sparse owner L hu,mul_sum]
    simp only [coeff,ite_eq_left he,mul_one,mul_assoc,small]
  simp [capped,coeff,he]

/-- A coefficient is a sum of the two-sided communication tests on the corners. -/
@[expose] def series (R Q B : ℕ) (p : X → ℝ) (q : Y → ℝ)
    (f : X → I → A) (g : Y → I → A) (x : X) (y : Y)
    (owner : J → I) (L : Finset J) (S : Finset J) :=
  ∑ z ∈ lowBox I R Q,
    ∑ U ∈ (positiveSet z).powerset, coeff B p q f g x y owner L z U S

theorem series_exact [Zero A] (hp : Source p 0) (hq : Source q 0)
    (h : ∀ i, counts owner L i ≤ R) (safe : ¬ overflow B Q p q f g x y owner L) :
    ∑ S ∈ small J Q, series R Q B p q f g x y owner L S * (if S ⊆ L then 1 else 0) =
      if L = ∅ then 1 else 0 := by
  rw [← mixed_low hp hq h safe]
  simp only [series,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_comm]
  exact sum_congr rfl fun U _ => (coeff_corner (mem_filter.mp hz).2 U).symm

end PolylogExtractors.Mosaic.Joint

end

/-! ## One disjoint list case for each possible first set at every word -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I R : Type} [Fintype I] [Fintype R]

/-- All word and row pairs whose row belongs to that word's list. -/
@[expose] def board (E : I → Finset R) : Finset (I × R) :=
  univ.filter fun j => j.2 ∈ E j.1

theorem board_mem {E : I → Finset R} {j : I × R} :
    j ∈ board E ↔ j.2 ∈ E j.1 := by simp [board]

theorem board_counts (E : I → Finset R) (i : I) :
    counts Prod.fst (board E) i = (E i).card := by
  unfold counts
  refine card_bij' (fun j _ => j.2) (fun r _ => (i,r)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨he,h⟩ := mem_filter.mp hj
    rw [← h]
    exact board_mem.mp he
  · exact fun _ h => mem_filter.mpr ⟨board_mem.mpr h,rfl⟩
  intro j hj
  exact Prod.ext (mem_filter.mp hj).2.symm rfl

theorem board_size {E : I → Finset R} {p : ℕ} (h : ∀ i, (E i).card ≤ p) :
    (board E).card ≤ Fintype.card I * p := by
  rw [← counts_total Prod.fst, bitSum]
  calc
    _ ≤ ∑ _i : I, p := sum_le_sum fun i _ => (board_counts E i).trans_le (h i)
    _ = _ := by rw [sum_const,smul_eq_mul,card_univ]

variable [LinearOrder R]

/-- All positions at which an empty row would contradict the proposed lists. -/
@[expose] def forbidden (p : ℕ) (S : I → Finset R) :=
  (univ : Finset (I × R)).filter fun j => banned p (S j.1) j.2

theorem listed_iff {S E : I → Finset R} {p : ℕ} (hs : ∀ i, (S i).card ≤ p) :
    (fun i => firstRows p (E i)) = S ↔
      board S ⊆ board E ∧ board E ∩ forbidden p S = ∅ := by
  constructor
  · intro he
    have h (i : I) := (first_iff (E := E i) (hs i)).mp (congrFun he i)
    refine ⟨fun j hj => board_mem.mpr ((h j.1).1 (board_mem.mp hj)),?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨ha,hb⟩ := mem_inter.mp hj
    exact (h j.1).2 _ (board_mem.mp ha) (mem_filter.mp hb).2
  rintro ⟨he,hb⟩
  funext i
  refine (first_iff (hs i)).mpr ⟨fun j hj =>
    board_mem.mp (he ((board_mem (j := (i,j))).mpr hj)),?_⟩
  intro j hj hm
  exact eq_empty_iff_forall_notMem.mp hb (i,j)
    (mem_inter.mpr ⟨board_mem.mpr hj,mem_filter.mpr ⟨mem_univ _,hm⟩⟩)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Expanding the simultaneous answer into disjoint list cases -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I : Type} [Fintype I] {a p : ℕ}

/-- All candidate lists of at most p rows, including short lists for a zero answer. -/
@[expose] def lists (I : Type) [Fintype I] (a p : ℕ) :=
  Fintype.piFinset fun _ : I => small (Cuts.State a) p

theorem lists_mem {S : I → Finset (Cuts.State a)} :
    S ∈ lists I a p ↔ ∀ i, (S i).card ≤ p := by
  simp only [lists,Fintype.mem_piFinset,small,mem_filter,mem_univ,true_and]

theorem lists_card : (lists I a p).card ≤ 2^((a+1)*p*Fintype.card I) := by
  rw [lists,Fintype.card_piFinset,prod_const,card_univ,pow_mul]
  refine Nat.pow_le_pow_left ((sparse_count (I := Cuts.State a) p).trans ?_) _
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  rw [show Fintype.card (Cuts.State a) = 2^a by simp [Cuts.State],pow_succ]
  have := Nat.one_le_pow a 2 (by decide)
  omega

/-- Packing each word's first `p` rows gives all the requested answers. -/
@[expose] def answers (w : I → Word (p*a)) (E : I → Finset (Cuts.State a)) :=
  ∀ i, packRows p (E i) = w i

/-- Every target tuple has at most one matching case on a given set of empties. -/
theorem answers_sum (w : I → Word (p*a)) (E : I → Finset (Cuts.State a)) :
    (if answers w E then (1:ℂ) else 0) =
      ∑ S ∈ lists I a p,
        if answers w S ∧ board S ⊆ board E ∧ board E ∩ forbidden p S = ∅
          then (1:ℂ) else 0 := by
  let S (i : I) := firstRows p (E i)
  have hm : S ∈ lists I a p :=
    lists_mem.mpr (fun i => (first_card p (E i)).trans_le (min_le_left ..))
  rw [sum_eq_single_of_mem S hm]
  · have h := (listed_iff (lists_mem.mp hm)).mp (show (fun i => firstRows p (E i)) = S from rfl)
    have eq : answers w S ↔ answers w E := by simp only [answers,S,pack_first]
    simp only [eq,h.1,h.2,and_true]
  intro U hu hn
  exact ite_eq_right fun h => hn ((listed_iff (lists_mem.mp hu)).mpr h.2).symm

end PolylogExtractors.Mosaic.Joint

end
