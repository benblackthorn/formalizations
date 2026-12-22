module

public import PETalk

public section
noncomputable section

/-! # The response tables determine the transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Lottery
variable {n m a b ℓ t : ℕ}

/-- Remove the first transmitted bit and retain the remaining stream. -/
@[expose] def rest (w : Word (a+1)) : Word a := fun i => w i.succ

/-- Local reply functions determine the transcript as the unique mutually consistent pair of
streams. -/
@[expose] def Consistent (L : WordPair n → Word a × Word b) :=
  ∃ (f : Word n → Word b → Word a) (g : Word n → Word a → Word b),
    ∀ s i j, L s = (i,j) ↔ f s.1 j = i ∧ g s.2 i = j

theorem prepend_out (b : ZMod 2) (v : Word a) (w : Word (a+1)) :
    prepend b v = w ↔ b = w 0 ∧ v = rest w := by
  constructor
  · intro e
    subst w
    exact ⟨rfl,funext fun _ => rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact prepend_rest w

theorem solve {L : WordPair n → Word a × Word b} (p : Protocol a b L) :
    Consistent L := by
  induction p with
  | stop =>
    refine ⟨fun _ _ => 0,fun _ _ => 0,?_⟩
    intro s i j
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  | @left a b send next children ih =>
    unfold Consistent at ih
    choose f g r using ih
    refine ⟨fun x j => prepend (send x) (f (send x) x j),
      fun y i => g (i 0) y (rest i),?_⟩
    intro s i j
    simp only [Prod.mk.injEq,prepend_out]
    specialize r (send s.1) s (rest i) j
    rw [Prod.ext_iff] at r
    by_cases h : send s.1 = i 0
    · simp only [h,true_and] at r ⊢
      exact r
    simp [h]
  | @right a b send next children ih =>
    unfold Consistent at ih
    choose f g r using ih
    refine ⟨fun x j => f (j 0) x (rest j),fun y i => prepend (send y) (g (send y) y i),?_⟩
    intro s i j
    simp only [Prod.mk.injEq,prepend_out]
    specialize r (send s.2) s i (rest j)
    rw [Prod.ext_iff] at r
    by_cases h : send s.2 = j 0
    · simp only [h,true_and] at r ⊢
      exact r
    simp [h]

end Lottery

end PolylogExtractors.SplitState

end

/-! ## A table for the sent bits and the changed states -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Lottery
variable {n m ℓ t : ℕ}

/-- For each local word and incoming stream, store the outgoing stream
and the entire batch of changed words. -/
abbrev Sheet (n ℓ t : ℕ) := Word n → Word ℓ → Word ℓ × (Fin t → Word n)
/-- Two local tables specifying outgoing bits and all changed states. -/
abbrev Plan (n ℓ t : ℕ) := Sheet n ℓ t × Sheet n ℓ t

/-- Each table emits its prescribed stream upon receiving the opposite stream. -/
@[expose] def consistent (J : Plan n ℓ t) (s : WordPair n) (w : WordPair ℓ) :=
  (J.1 s.1 w.2).1 = w.1 ∧ (J.2 s.2 w.1).1 = w.2

/-- Select mutually consistent streams if possible, and use zero otherwise. -/
@[expose] def stream (J : Plan n ℓ t) (s : WordPair n) : WordPair ℓ :=
  if h : ∃ w, consistent J s w then h.choose else 0

/-- Pair of changed states at batch position i under the chosen streams. -/
@[expose] def goal (J : Plan n ℓ t) (s : WordPair n) (i : Fin t) : WordPair n :=
  ((J.1 s.1 (stream J s).2).2 i,(J.2 s.2 (stream J s).1).2 i)

theorem exact_stream (J : Plan n ℓ t) (s : WordPair n) (v : WordPair ℓ)
    (e : ∀ w, v = w ↔ consistent J s w) : stream J s = v := by
  have h : ∃ w, consistent J s w := ⟨v,(e v).mp rfl⟩
  rw [stream,dite_eq_left h]
  exact ((e _).mpr h.choose_spec).symm

theorem tables {L : WordPair n → WordPair ℓ} (h : Protocol ℓ ℓ L)
    (A : WordPair ℓ → Fin t → LocalMaps n) :
    ∃ J : Plan n ℓ t, ∀ s, stream J s = L s ∧
      ∀ i, goal J s i = ((A (L s) i).1 s.1,(A (L s) i).2 s.2) := by
  obtain ⟨f,g,e⟩ := solve h
  let X : Sheet n ℓ t := fun x w => (f x w,fun i => (A (f x w,w) i).1 x)
  let Y : Sheet n ℓ t := fun y w => (g y w,fun i => (A (w,g y w) i).2 y)
  refine ⟨(X,Y),fun s => ?_⟩
  have c : stream (X,Y) s = L s := exact_stream _ _ _ (fun w => e s w.1 w.2)
  have y := (e s (L s).1 (L s).2).mp rfl
  refine ⟨c,fun i => ?_⟩
  simp only [goal,c,X,Y,y,Prod.mk.eta]

end Lottery

end PolylogExtractors.SplitState

end

/-! ## A batch and its fixed list of observed positions -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {n m ℓ t : ℕ}

/-- Both communication streams and the ordered list of t reports. -/
abbrev Output (m ℓ t : ℕ) := WordPair ℓ × (Fin t → Report m)

/-- Record both streams and decode each changed pair, marking unchanged pairs separately. -/
@[expose] def observe (D : Decoder n m) (J : Plan n ℓ t) (s : WordPair n) : Output m ℓ t :=
  (stream J s,fun i => if goal J s i = s then none else some (D (goal J s i)))

theorem static_list (F : Request n m ℓ) (l : Permitted false F) (t : ℕ) :
    ∃ A : WordPair ℓ → Fin t → LocalMaps n, ∀ D w s i,
      history D F w s t i = report D (A w i) s := by
  have h := l.resolve_left Bool.false_ne_true
  induction t with
  | zero => exact ⟨fun _ => Fin.elim0,fun _ _ _ i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨A,e⟩ := ih
    refine ⟨fun w => Fin.cons (F w t (fun _ => none)) (A w),?_⟩
    intro D w s i
    cases i using Fin.cases
    · simp only [history,Fin.cons_zero,h w t _ (fun _ => none)]
    next i => exact e D w s i

theorem observation {L : WordPair n → WordPair ℓ} (h : Protocol ℓ ℓ L)
    (F : Request n m ℓ) (l : Permitted false F) (t : ℕ) :
    ∃ J : Plan n ℓ t, ∀ D s, observe D J s = (L s,history D F (L s) s t) := by
  obtain ⟨A,e⟩ := static_list F l t
  obtain ⟨J,r⟩ := tables h A
  refine ⟨J,fun D s => Prod.ext (r s).1 (funext fun i => ?_)⟩
  simp only [observe,(r s).2,e,report]

end Lottery

end PolylogExtractors.SplitState

end

/-! ## Counts for a finite labeling -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {I Z : Type} [Fintype I] [Fintype Z] {n m a b ℓ t : ℕ} {ε θ : ℝ}

/-- Number of positions where the labeling u takes value z. -/
@[expose] def freq (u : I → Z) (z : Z) := (univ.filter fun i => u i = z).card

/-- All labelings with the same symbol multiplicities as u. -/
@[expose] def typeClass (u : I → Z) := univ.filter fun v : I → Z => freq v = freq u

theorem same_type (u v : I → Z) : v ∈ typeClass u ↔ freq v = freq u := by
  simp only [typeClass,mem_filter,mem_univ,true_and]

omit [Fintype Z] in
theorem freq_eq (u : I → Z) (z : Z) :
    freq u z = ∑ i, if u i = z then 1 else 0 := by
  rw [← sum_filter]
  simp [freq]

theorem freq_total (u : I → Z) : ∑ z, freq u z = Fintype.card I := by
  simp only [freq_eq]
  rw [sum_comm]
  simp

omit [Fintype Z] in
theorem switch_eq (u : I → Z) (i : I) (c z : Z) :
    freq (Function.update u i c) z + (if u i = z then 1 else 0) =
      freq u z + (if c = z then 1 else 0) := by
  have e (v : I → Z) : freq v z =
      ∑ j ∈ univ.erase i, (if v j = z then 1 else 0) + (if v i = z then 1 else 0) := by
    rw [freq_eq]
    exact (sum_erase_add _ _ (mem_univ i)).symm
  rw [e,e,Function.update_self]
  have q : (∑ j ∈ univ.erase i, if Function.update u i c j = z then 1 else 0) =
      ∑ j ∈ univ.erase i, if u j = z then 1 else 0 := by
    exact sum_congr rfl fun j h => by rw [Function.update_of_ne (mem_erase.mp h).1]
  rw [q]
  omega

end Lottery

end PolylogExtractors.SplitState

end

/-! ## Moving one occurrence between two symbols -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {I Z : Type} [Fintype I] [Fintype Z] {n m a b ℓ t : ℕ} {ε θ : ℝ}

/-- Labelings of the prescribed type with a distinguished occurrence of z. -/
@[expose] def tickets (u : I → Z) (z : Z) :=
  univ.filter fun p : (I → Z) × I => freq p.1 = freq u ∧ p.1 p.2 = z

theorem tickets_eq (u : I → Z) (z : Z) :
    (tickets u z).card = (typeClass u).card * freq u z := by
  have sum_const_zero_or_one (P : ((I → Z) × I) → Prop) [DecidablePred P] :
      (∑ p, if P p then 1 else 0) = (univ.filter P).card := by
    rw [← sum_filter]; simp
  rw [tickets,← sum_const_zero_or_one,Fintype.sum_prod_type]
  calc
    _ = ∑ v : I → Z, if freq v = freq u then freq u z else 0 := by
      refine sum_congr rfl fun v _ => ?_
      by_cases e : freq v = freq u
      · simp only [e,true_and,↓reduceIte]
        exact (freq_eq v z).symm.trans (congrFun e z)
      simp [e]
    _ = _ := by rw [← sum_filter,sum_const]; rfl

theorem switch_count (u : I → Z) (i : I) (c : Z) :
    (typeClass u).card * freq u (u i) ≤
      (typeClass (Function.update u i c)).card * freq (Function.update u i c) c := by
  rw [← tickets_eq,← tickets_eq]
  let move := fun p : (I → Z) × I => (Function.update p.1 p.2 c,p.2)
  refine card_le_card_of_injOn move ?_ ?_
  · intro p hp
    obtain ⟨e,d⟩ := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _,?_,Function.update_self _ _ _⟩
    funext z
    have v := switch_eq p.1 p.2 c z
    rw [e,d,← switch_eq u i c z] at v
    exact Nat.add_right_cancel v
  · have back (p) (hp : p ∈ tickets u (u i)) :
        Function.update (move p).1 (move p).2 (u i) = p.1 := by
      change Function.update (Function.update p.1 p.2 c) p.2 (u i) = _
      rw [Function.update_idem,← (mem_filter.mp hp).2.2,Function.update_eq_self]
    intro p hp q hq e
    refine Prod.ext ((back p hp).symm.trans ?_) (show (move p).2 =
      (move q).2 from congrArg Prod.snd e)
    rw [e,back q hq]

end Lottery

end PolylogExtractors.SplitState

end

/-! ## Equal counts maximize the number of labelings -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {I Z : Type} [Fintype I] [Fintype Z] {n m a b ℓ t : ℕ} {ε θ : ℝ}

/-- Every symbol occurs at exactly r positions. -/
@[expose] def Balanced (r : ℕ) (u : I → Z) := ∀ z, freq u z = r

theorem type_regular (u : I → Z)
    (maximal : ∀ v : I → Z, (typeClass v).card ≤ (typeClass u).card) (x y : Z) :
    freq u x ≤ freq u y + 1 := by
  by_contra! h
  have hp : 0 < (typeClass u).card :=
    card_pos.mpr ⟨u,(same_type u u).mpr rfl⟩
  have hx : 0 < freq u x := by omega
  obtain ⟨i,hi⟩ := card_pos.mp hx
  have e := (mem_filter.mp hi).2
  have ne : x ≠ y := fun he => by rw [he] at h; omega
  have q := switch_count u i y
  have d := switch_eq u i y y
  simp only [e,ne,↓reduceIte,add_zero] at d
  rw [e,d] at q
  exact (Nat.mul_lt_mul_of_pos_left h hp).not_ge
    (q.trans (Nat.mul_le_mul_right _ (maximal _)))

theorem maximal_balanced {r : ℕ} (count : Fintype.card I = Fintype.card Z * r)
    (u : I → Z) (maximal : ∀ v : I → Z, (typeClass v).card ≤ (typeClass u).card) :
    Balanced r u := by
  have e : ∑ z, freq u z = ∑ _ : Z, r := by
    rw [freq_total,count,sum_const,card_univ,smul_eq_mul]
  intro z
  rcases lt_trichotomy (freq u z) r with h|h|h
  · exact False.elim (e.not_lt (sum_lt_sum
      (fun x _ => by have := type_regular u maximal x z; omega) ⟨z,mem_univ z,h⟩))
  · exact h
  exact False.elim (e.symm.not_lt (sum_lt_sum
    (fun x _ => by have := type_regular u maximal z x; omega) ⟨z,mem_univ z,h⟩))

end Lottery

end PolylogExtractors.SplitState

end

/-! ## The chance of drawing a balanced labeling -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {I Z : Type} [Fintype I] [Fintype Z] {n m a b ℓ t : ℕ} {ε θ : ℝ}

/-- Multiplicity of z encoded as an integer between zero and the domain size. -/
@[expose] def hist (u : I → Z) (z : Z) : Fin (Fintype.card I + 1) :=
  ⟨freq u z,Nat.lt_succ_of_le (card_le_univ _)⟩

theorem balanced_card [Nonempty Z] {r : ℕ} (count : Fintype.card I = Fintype.card Z * r) :
    Fintype.card (I → Z) ≤ (Fintype.card I + 1)^Fintype.card Z *
      (univ.filter (Balanced (I := I) (Z := Z) r)).card := by
  obtain ⟨u,_,m⟩ := exists_max_image univ (fun v : I → Z => (typeClass v).card) univ_nonempty
  have b := maximal_balanced count u (fun v => m v (mem_univ _))
  let H := Z → Fin (Fintype.card I+1)
  have c (w : H) : (univ.filter fun v : I → Z => hist v = w).card ≤
      (univ.filter (Balanced (I := I) (Z := Z) r)).card := by
    by_cases h : ∃ v : I → Z, hist v = w
    · obtain ⟨v,rfl⟩ := h
      refine (le_trans ?_ (m v (mem_univ _))).trans ?_
      · refine card_le_card fun x hx => (same_type v x).mpr ?_
        exact funext fun z => congrArg Fin.val (congrFun (mem_filter.mp hx).2 z)
      refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,fun z => ?_⟩
      rw [(same_type u x).mp hx,b z]
    · push Not at h
      simp [h]
  have e := card_eq_sum_card_fiberwise (f := hist (I := I) (Z := Z))
    (s := univ) (t := univ) (fun _ _ => mem_univ _)
  rw [card_univ] at e
  refine e.le.trans ((sum_le_sum fun w _ => c w).trans_eq ?_)
  simp [H]

theorem balanced_probability [Nonempty Z] {r : ℕ} (count : Fintype.card I = Fintype.card Z * r) :
    1 ≤ ((Fintype.card I : ℝ) + 1)^Fintype.card Z *
      avg (fun u : I → Z => if Balanced r u then (1:ℝ) else 0) := by
  rw [avg,← sum_filter,sum_const,nsmul_eq_mul,mul_one,← mul_div_assoc,
    le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),one_mul]
  exact_mod_cast balanced_card count

end Lottery

end PolylogExtractors.SplitState

end

/-! ## Few labels on which a fixed test depends -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {I : Type} {t : ℕ}

/-- Each position consults at most t other positions and never itself. -/
structure Reads (I : Type) (t : ℕ) where
  /-- Other positions whose labels may affect the local test. -/
  refs : I → Finset I
  short : ∀ i, (refs i).card ≤ t
  other : ∀ i, i ∉ refs i

namespace Reads
variable (d : Reads I t)

/-- Positions in s whose tests may use the label at i. -/
@[expose] def incoming (s : Finset I) (i : I) := s.filter fun j => i ∈ d.refs j

theorem sparse (s : Finset I) (h : s.Nonempty) :
    ∃ i ∈ s, (d.incoming s i).card ≤ t := by
  have e (i) : (d.incoming s i).card = ∑ j ∈ s, if i ∈ d.refs j then 1 else 0 := by
    rw [← sum_filter]
    simp [incoming]
  have b : ∑ i ∈ s, (d.incoming s i).card ≤ ∑ _ ∈ s, t := by
    simp only [e]
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact (card_le_card fun i hi => (mem_filter.mp hi).2).trans (d.short j)
  by_contra! ne
  exact b.not_gt (sum_lt_sum_of_nonempty h ne)

theorem free (s : Finset I) (i : I) (b : (d.incoming s i).card ≤ t)
    (f : I → Fin (2*t+1)) :
    ∃ c, ∀ j ∈ s, (i ∈ d.refs j ∨ j ∈ d.refs i) → f j ≠ c := by
  have e : ((d.incoming s i ∪ d.refs i).image f).card < (univ : Finset (Fin (2*t+1))).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (card_image_le.trans ((card_union_le _ _).trans
      (Nat.add_le_add b (d.short i)))) (by omega)
  obtain ⟨c,_,v⟩ := exists_mem_notMem_of_card_lt_card e
  refine ⟨c,fun j hj w n => v (mem_image.mpr ⟨j,mem_union.mpr ?_,n⟩)⟩
  exact w.imp_left (fun h => mem_filter.mpr ⟨hj,h⟩)

end Reads
end Lottery

end PolylogExtractors.SplitState

end
