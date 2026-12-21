module

public import PEBalls

public section
noncomputable section

/-! # Summing the supporting lines over all output letters -/

section

open Classical

namespace PolylogExtractors

namespace Labels

open Finset

variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I]
  {s : Finset X} {x : X} {i : I}

variable {Z : Type} [Fintype Z] [Nonempty Z] {g : X → Z} {C : Finset Z}

/-- Support of the column fiber at a given output. -/
@[expose] def chunk (s : Finset X) (g : X → Z) (z : Z) := s.filter fun x => g x = z

omit [Fintype X] [Fintype Z] [Nonempty Z] in
theorem parts (h : s.image g ⊆ C) :
    (∑ c ∈ C, ((chunk s g c).card:ℝ)) = s.card := by
  have e (c : Z) : ((chunk s g c).card : ℝ) =
      ∑ x ∈ s, if g x = c then (1:ℝ) else 0 := by
    simp [chunk]
  simp_rw [e]
  rw [sum_comm]
  simp only [sum_ite_eq]
  have a : (∑ x ∈ s, if g x ∈ C then (1:ℝ) else 0) = ∑ _ ∈ s, (1:ℝ) :=
    sum_congr rfl fun x hx => ite_eq_left (h (mem_image_of_mem _ hx))
  simpa using a

omit [Fintype X] [Nonempty I] in
theorem whole (s : Finset X) (f : X → I) : ∑ i, count s i f = s.card := by
  unfold count
  rw [sum_comm]
  simp

omit [Fintype Z] [Nonempty Z] in
theorem charge {ρ μ : ℝ} (h : s.image g ⊆ C) (hz : 0 < μ)
    (hm : C.card * μ = s.card * chance I) (i : I) :
    s.card * chance I * excess ρ μ ≤
    avg (fun f => ∑ c ∈ C, pos (count (chunk s g c) i f - ρ*μ)) +
      s.card * chance I ^ 2 / 2 := by
  let a := ρ*μ
  let j := ⌊a⌋₊
  have ha : a < j+1 := Nat.lt_floor_add_one a
  have hp := chance_pos I
  have pt (c : Z) :
      μ * excess ρ μ + delta j a μ * ((chunk s g c).card * chance I - μ) ≤
      avg (fun f => pos (count (chunk s g c) i f - ρ*μ)) +
        (chunk s g c).card * chance I ^ 2 / 2 := by
    rw [← at_mean hz]
    exact (support ha hz.le (by positivity)).trans (bin_call _ _ ha)
  have hsum := sum_le_sum (s := C) (fun c _ => pt c)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_assoc, hm,
    ← mul_sum, sum_sub_distrib, ← sum_mul, parts h, sum_const, nsmul_eq_mul, hm,
    sub_self, mul_zero, add_zero, sum_add_distrib, ← sum_div, ← sum_mul, parts h] at hsum
  rw [Avg.sum]
  exact hsum

omit [Fintype Z] [Nonempty Z] in
theorem total {ρ μ : ℝ} (h : s.image g ⊆ C) (hz : 0 < μ)
    (hm : C.card * μ = s.card * chance I) :
    s.card * excess ρ μ ≤
    avg (fun f => ∑ i : I, ∑ c ∈ C, pos (count (chunk s g c) i f - ρ*μ)) +
      s.card * chance I / 2 := by
  have a := sum_le_sum (s := univ) fun (i : I) _ => charge (ρ := ρ) h hz hm i
  rw [Avg.sum]
  rw [sum_const, nsmul_eq_mul, card_univ, sum_add_distrib, sum_const, nsmul_eq_mul,
    card_univ, show ∀ u v : ℝ, u * (s.card * v * excess ρ μ) =
      s.card * (u*v) * excess ρ μ by intros; ring,
    chance_mul, mul_one, show ∀ u v : ℝ, u * (s.card * v^2 / 2) =
      s.card * v * (u*v)/2 by intros; ring, chance_mul, mul_one] at a
  exact a

/-- Replacing each label's actual size by its mean costs at most half
    the square root of the alphabet to support ratio. -/
theorem shift (s : Finset X) (I : Type) [Fintype I] [Nonempty I] (hs : 0 < s.card) :
    avg (fun f => ∑ i : I, pos (count s i f - s.card * chance I)) ≤
      s.card * Real.sqrt (Fintype.card I / (s.card:ℝ)) / 2 := by
  have eq (f : X → I) : ∑ i, (count s i f - s.card * chance I) = 0 := by
    rw [sum_sub_distrib, whole, sum_const, nsmul_eq_mul, card_univ, mul_left_comm,
      chance_mul, mul_one, sub_self]
  simp_rw [TV.positive (eq _)]
  rw [Avg.div, Avg.sum]
  refine div_le_div_of_nonneg_right ((sum_le_sum fun i _ => fluctuation s i).trans ?_)
    (by norm_num)
  rw [sum_const, card_univ, nsmul_eq_mul]
  apply le_of_sq_le_sq _ (by positivity)
  have hp := chance_pos I
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), chance]
  apply le_of_eq
  field_simp

private theorem swap {x a b L : ℝ} (hL : 0 < L) :
    pos (x - a/L) ≤ pos (x-b/L) + pos (b-a)/L := by
  apply max_le
  · calc
      _ = x-b/L + (b-a)/L := by ring
      _ ≤ _ := add_le_add (le_max_left _ _)
        (div_le_div_of_nonneg_right (le_max_left _ _) hL.le)
  · exact add_nonneg (le_max_right _ _) (div_nonneg (le_max_right _ _) hL.le)

omit [Fintype X] [Nonempty I] in
theorem moved {ρ μ : ℝ} (f : X → I)
    (ha : ρ*μ = s.card * chance I / Fintype.card Z)
    (C : Finset Z) (g : X → Z) :
    (∑ i : I, ∑ z ∈ C, pos (count (chunk s g z) i f - ρ*μ)) ≤
      (∑ i, ∑ z, pos (count (chunk s g z) i f - count s i f / Fintype.card Z)) +
      ∑ i, pos (count s i f - s.card * chance I) := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp_rw [ha]
  let G (z : Z) := count (chunk s g z) i f
  have hL : (0:ℝ) < Fintype.card Z := by positivity
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ C)
    (fun _ _ _ => le_max_right _ _)) ?_
  have h := sum_le_sum (s := univ) fun z _ =>
    swap (x := G z) (a := s.card * chance I) (b := count s i f) hL
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hL.ne'] at h
  exact h

theorem advantage (I : Type) [Fintype I] [Nonempty I] {ρ μ : ℝ}
    (h : s.image g ⊆ C) (hz : 0 < μ) (hs : 0 < s.card)
    (hm : C.card * μ = s.card * chance I)
    (ha : ρ*μ = s.card * chance I / Fintype.card Z) :
    s.card * (excess ρ μ - chance I/2 - Real.sqrt (Fintype.card I / (s.card:ℝ))/2) ≤
      avg (fun f => ∑ i : I, ∑ z,
        pos (count (chunk s g z) i f - count s i f / Fintype.card Z)) := by
  have p := Avg.mono fun f => moved f ha C g
  rw [Avg.add] at p
  linarith [total (ρ := ρ) h hz hm, shift s I hs]

end Labels
end PolylogExtractors

end

/-! ## A test for each labeling and each column -/

section

open Classical

namespace PolylogExtractors

namespace Labels

open Finset

variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I]
  {s : Finset X} {x : X} {i : I}

variable {Z : Type} [Fintype Z] [Nonempty Z] {g : X → Z} {C : Finset Z}

omit [Fintype X] [Nonempty I] in
theorem groups (f : X → I) (s : Finset X) (w : I → ℝ) :
    ∑ i, count s i f * w i = ∑ x ∈ s, w (f x) := by
  simp only [count, sum_mul, ite_mul, zero_mul, one_mul]
  rw [sum_comm]
  simp

omit [Fintype X] [Nonempty I] [Nonempty Z] in
theorem centered (f : X → I) (s : Finset X) (g : X → Z) (T : I → Z → ℝ) :
    (∑ i, ∑ z, (count (chunk s g z) i f - count s i f / Fintype.card Z) * T i z) =
      ∑ x ∈ s, (T (f x) (g x) - avg (T (f x))) := by
  simp only [sub_mul, sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    simp_rw [groups f, chunk, sum_filter]
    rw [sum_comm]
    simp
  · simp only [← mul_sum, div_mul_eq_mul_div, mul_div_assoc, groups f, avg, ← sum_div]

/-- Accept in cells with more points than the uniform benchmark for that label. -/
@[expose] def test (s : Finset X) (g : X → Z) (f : X → I) (i : I) (z : Z) : ℝ :=
  if count s i f / Fintype.card Z < count (chunk s g z) i f then 1 else 0

omit [Fintype X] [Nonempty I] [Nonempty Z] [Fintype I] in
theorem test_bounds (s : Finset X) (g : X → Z) (f : X → I) (i : I) (z : Z) :
    0 ≤ test s g f i z ∧ test s g f i z ≤ 1 := by
  unfold test
  split <;> simp

omit [Fintype X] [Nonempty I] [Nonempty Z] in
theorem test_value (s : Finset X) (g : X → Z) (f : X → I) :
    (∑ i, ∑ z, pos (count (chunk s g z) i f - count s i f / Fintype.card Z)) =
      ∑ x ∈ s, (test s g f (f x) (g x) - avg (test s g f (f x))) := by
  rw [← centered f s g]
  refine sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_
  unfold test pos
  split
  · next h => rw [mul_one, max_eq_left (sub_nonneg.mpr h.le)]
  · next h => rw [mul_zero, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

/-- Choose one assignment to work on all columns in the average. -/
theorem assignment {Y : Type} [Fintype Y] [Nonempty Y] (I : Type) [Fintype I] [Nonempty I]
    (G : Y → X → Z) {M : ℕ} {ρ μ : ℝ}
    (h : ∀ y, (s.image (G y)).card ≤ M) (hM : M ≤ Fintype.card Z)
    (hz : 0 < μ) (hs : 0 < s.card)
    (hm : M * μ = s.card * chance I)
    (ha : ρ*μ = s.card * chance I / Fintype.card Z) :
    ∃ f : X → I,
      s.card * (excess ρ μ - chance I/2 - Real.sqrt (Fintype.card I / (s.card:ℝ))/2) ≤
      avg (fun y => ∑ x ∈ s, (test s (G y) f (f x) (G y x) - avg (test s (G y) f (f x)))) := by
  let S (f : X → I) (y : Y) :=
    ∑ x ∈ s, (test s (G y) f (f x) (G y x) - avg (test s (G y) f (f x)))
  obtain ⟨f,hf⟩ := Avg.above fun f => avg (S f)
  refine ⟨f,le_trans ?_ hf⟩
  rw [Avg.interchange]
  refine Avg.ge fun y => ?_
  obtain ⟨C,hC,_,e⟩ := exists_subsuperset_card_eq (subset_univ _) (h y)
    (by simpa only [card_univ] using hM)
  have a := advantage I hC hz hs (by rwa [e]) ha
  simp_rw [test_value] at a
  exact a

end Labels
end PolylogExtractors

end

/-! ## A largest column realizes all the letters -/

section

open Classical

namespace PolylogExtractors

namespace Labels

open Finset

variable {n k t l M : ℕ} {F : Word n × Word n → Word l} {mode : Mode}

/-- Range of the output, for a fixed value of the second summand or input. -/
@[expose] def column (mode : Mode) (F : Word n × Word n → Word l) (y : Word n) :=
  Set.range fun x => F (read mode x y)

theorem largest (mode : Mode) (F : Word n × Word n → Word l) :
    ∃ y, Nat.card (column mode F y) = letters mode F := by
  cases mode with
  | true =>
    refine ⟨0,?_⟩
    simp [column, letters, read]
  | false =>
    obtain ⟨y,_,e⟩ := exists_mem_eq_sup (univ : Finset (Word n)) univ_nonempty
      (fun y => Nat.card (Set.range fun x => F (x,y)))
    exact ⟨y,e.symm⟩

theorem upper (mode : Mode) (F : Word n × Word n → Word l) (y : Word n) :
    Nat.card (column mode F y) ≤ letters mode F := by
  cases mode with
  | false => exact le_sup (f := fun z => Nat.card (Set.range fun x => F (x,z))) (mem_univ y)
  | true =>
    apply Nat.card_le_card_of_injective (f := fun v => (⟨v.val,by
      obtain ⟨x,h⟩ := v.property
      exact ⟨x+y,h⟩⟩ : Set.range fun z => F (z,0)))
    intro v w h
    exact Subtype.ext (congrArg (fun a : Set.range (fun z => F (z,0)) => a.val) h)

theorem small (mode : Mode) (F : Word n × Word n → Word l) (s : Finset (Word n))
    (y : Word n) :
    (s.image (fun x => F (read mode x y))).card ≤ letters mode F := by
  apply le_trans _ (upper mode F y)
  rw [column, Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_range]
  exact card_le_card (image_subset_image (subset_univ s))

theorem size (mode : Mode) (F : Word n × Word n → Word l) :
    0 < letters mode F ∧ letters mode F ≤ Fintype.card (Word l) := by
  obtain ⟨y,e⟩ := largest mode F
  rw [← e, column, Nat.card_eq_fintype_card]
  exact ⟨Fintype.card_pos, Fintype.card_le_of_injective _ Subtype.val_injective⟩

theorem realize (mode : Mode) (F : Word n × Word n → Word l) :
    ∃ (y : Word n) (a : Fin (letters mode F) → Word n),
      Function.Injective (fun i => F (read mode (a i) y)) := by
  obtain ⟨y,h⟩ := largest mode F
  rw [column, Nat.card_eq_fintype_card] at h
  let e := (Fintype.equivFinOfCardEq h).symm
  choose a ha using fun i => (e i).property
  refine ⟨y,a,?_⟩
  intro i j hij
  apply e.injective
  exact Subtype.ext ((ha i).symm.trans (hij.trans (ha j)))

theorem injective_read (mode : Mode) (x : Word n) :
    Function.Injective (fun y => read mode x y) := by
  intro y z h
  cases mode with
  | false => exact congrArg Prod.snd h
  | true => exact add_left_cancel (congrArg Prod.fst h : x+y = x+z)

/-- Colliding reports at a fixed first input occupy at most one column each. -/
theorem marker (mode : Mode) (x : Word n) (a : Fin t → Word n × Word n) :
    (∑ y, if ∃ j, a j = read mode x y then (1:ℝ) else 0) ≤ t := by
  let B := univ.filter fun y => ∃ j, a j = read mode x y
  have h : B.image (read mode x) ⊆ univ.image a := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj⟩ := (mem_filter.mp hy).2
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  have h₁ := (card_le_card h).trans card_image_le
  rw [card_image_of_injective _ (injective_read mode x), card_univ, Fintype.card_fin] at h₁
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h₁

end Labels
end PolylogExtractors

end

/-! ## Robustness forces a large image on the free input -/

section

open Classical

namespace PolylogExtractors

namespace ListCase

open Finset

variable {v : ListCase} {n d m j s k : ℕ} {a : Bool}

variable {l : ℕ} {mode : Mode} {F : Word v.n × Word v.n → Word l}

theorem column_surj (w : fullColumn mode F) : (letters mode F:ℝ) = 2^l := by
  obtain ⟨y,t⟩ := w
  have c : (univ.image (fun x => F (read mode x y))) = univ := by
    ext z
    simpa using t z
  have a := Labels.small mode F univ y
  rw [c,card_univ] at a
  rw [le_antisymm (Labels.size mode F).2 a,TV.card_real]

end ListCase
end PolylogExtractors

end

/-! ## Share of the two branches in the base construction -/

section

open Classical

namespace PolylogExtractors

namespace ListCase

open Finset

variable {v : ListCase} {n d m j s k : ℕ} {a : Bool}

theorem eps_pos (v : ListCase) : 0 < v.eps := by unfold eps; positivity

theorem eps_le_one (v : ListCase) : v.eps ≤ 1 :=
  div_le_self zero_le_one (one_le_pow₀ (by norm_num))

end ListCase
end PolylogExtractors

end
