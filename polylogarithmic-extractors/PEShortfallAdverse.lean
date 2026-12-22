module

public import PEBlockLaw

public section
noncomputable section

/-! # The exact deficit of an observation and an output color -/

section

open Classical

namespace PolylogExtractors

namespace Urn

open Finset

variable {X : Type} [Fintype X] {s t i n R B j : ℕ} {μ : ℝ}

variable {Y I D E L : Type} [Fintype Y] [Fintype I] [Fintype D] [Fintype E]
  [Fintype L] {m k l u : ℕ} {size : I → ℕ}

/-- Number of columns yielding this color in the given row. -/
@[expose] def count (y : D × E ↪ Y) (F : X → Y → Word m)
    (d : D) (z : Word m) (x : X) : ℕ :=
  ∑ e : E, if F x (y (d,e)) = z then 1 else 0

omit [Fintype Y] [Fintype D] in
theorem total (y : D × E ↪ Y) (F : X → Y → Word m) (d : D) :
    (∑ z, ∑ a, count y F d z a) = Fintype.card X * Fintype.card E := by
  rw [sum_comm]
  unfold count
  simp only [show ∀ a : X, (∑ z : Word m, ∑ e : E,
    if F a (y (d,e)) = z then 1 else 0 : ℕ) = Fintype.card E from fun a => by
      rw [sum_comm]; simp]
  simp

omit [Fintype X] [Fintype Y] [Fintype L] in
theorem at_label (p : D × I ↪ L) (d : D) (i : I) (f : Steps size → D × E → ℝ) :
    (∑ a : Steps size, ∑ b : D × E, if p (b.1,a.1) = p (d,i) then f a b else 0) =
      ∑ j : Fin (size i), ∑ e, f ⟨i,j⟩ (d,e) := by
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,p.injective.eq_iff,Prod.mk.injEq]
  rw [sum_eq_single i]
  · exact sum_congr rfl fun j _ => by simp
  · intro a _ h
    simp [h]
  · simp

omit [Fintype L] in
theorem table (x : Steps size ↪ X) (y : D × E ↪ Y) (F : X → Y → Word m)
    (g : X → Y → L) (p : D × I ↪ L) (h : ∀ a b, g (x a) (y b) = p (b.1,a.1))
    (d : D) (i : I) (z : Word m) :
    -TV.gap (law x) (law y) (fun _ _ => 1) g F (p (d,i)) z =
      ((size i:ℝ)*Fintype.card E / 2^m -
        ((∑ j, count y F d z (block x i j) : ℕ):ℝ)) /
        (Fintype.card (Steps size) * (Fintype.card (D × E):ℝ)) := by
  rw [gap_index]
  simp only [h]
  rw [at_label]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,count,
    Nat.cast_sum]
  congr 1
  apply congrArg₂ (· - ·)
  · ring
  refine sum_congr rfl fun j _ => sum_congr rfl fun e _ => ?_
  change (if F (x ⟨i,j⟩) (y (d,e)) = z then (1:ℝ) else 0) =
    ((if F (x ⟨i,j⟩) (y (d,e)) = z then 1 else 0 : ℕ):ℝ)
  split <;> simp

theorem negative (μ : X → ℝ) (ν : Y → ℝ) (g : X → Y → L) (F : X → Y → Word m)
    (p : D × I ↪ L) :
    (∑ d, ∑ i, ∑ z, pos (-TV.gap μ ν (fun _ _ => 1) g F (p (d,i)) z)) ≤
      distance μ ν (fun _ _ => 1) g F := by
  let a := fun j z => TV.gap μ ν (fun _ _ => 1) g F j z
  have w (j : L) : ∑ z, pos (-a j z) = ∑ z, pos (a j z) := by
    rw [TV.positive (a := fun z => -a j z) (by
      rw [sum_neg_distrib,TV.gap_zero,neg_zero]),TV.positive (TV.gap_zero μ ν _ _ _ j)]
    simp only [abs_neg]
    rfl
  rw [TV.dist_eq]
  simp only [← show a = TV.gap μ ν (fun _ _ => 1) g F from rfl,w]
  rw [← Fintype.sum_prod_type (fun b : D × I => ∑ z, pos (a (p b) z)),
    ← sum_map univ p (fun j => ∑ z, pos (a j z))]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun _ _ _ => sum_nonneg fun _ _ => le_max_right _ _

end Urn
end PolylogExtractors

end

/-! ## A lower bound on distance from the deficits of one deal -/

section

open Classical

namespace PolylogExtractors

namespace Urn

open Finset

variable {X : Type} [Fintype X] {s t i n R B j : ℕ} {μ : ℝ}

variable {Y I D E L : Type} [Fintype Y] [Fintype I] [Fintype D] [Fintype E]
  [Fintype L] {m k l u : ℕ} {size : I → ℕ}

/-- Permute the first support in its ambient space. -/
@[expose] def deal (x : Steps size ↪ X) (π : Equiv.Perm X) := x.trans π.toEmbedding

/-- Total color deficit in one row block and one group of columns. -/
@[expose] def due (x : Steps size ↪ X) (y : D × E ↪ Y) (F : X → Y → Word m)
    (d : D) (i : I) :=
  ∑ z, pos ((size i:ℝ)*Fintype.card E / 2^m -
    ((∑ j, count y F d z (block x i j) : ℕ):ℝ))

theorem net (x : Steps size ↪ X) (y : D × E ↪ Y) (F : X → Y → Word m)
    (g : X → Y → L) (p : D × I ↪ L) (h : ∀ a b, g (x a) (y b) = p (b.1,a.1)) :
    (∑ d, ∑ i, due x y F d i) /
        (Fintype.card (Steps size) * (Fintype.card (D × E):ℝ)) ≤
    distance (law x) (law y) (fun _ _ => 1) g F := by
  refine le_trans (le_of_eq ?_) (negative _ _ _ _ p)
  simp only [due,sum_div,table x y F g p h]
  refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_
  unfold pos
  simp only [div_eq_mul_inv]
  rw [max_mul_of_nonneg _ _ (by positivity),zero_mul]

end Urn
end PolylogExtractors

end

/-! ## The number of hidden bits on the second side -/

section

open Classical

namespace PolylogExtractors

namespace Urn

open Finset

variable {X : Type} [Fintype X] {s t i n R B j : ℕ} {μ : ℝ}

variable {Y I D E L : Type} [Fintype Y] [Fintype I] [Fintype D] [Fintype E]
  [Fintype L] {m k l u : ℕ} {size : I → ℕ}

/-- In a pair all columns contribute to a count. With a disclosed second input
    a count concerns one column. -/
@[expose] def hidden (mode : Mode) (l : ℕ) :=
  match mode with
  | .pair => l
  | .sum => 0

end Urn
end PolylogExtractors

end

/-! ## A lower bound for one prescribed report in the pair problem -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn

variable {X Y : Type} [Fintype X] [Fintype Y] {R m : ℕ}

/-- Binomial shortfall for an s-by-c panel after subtracting the finite sampling correction. -/
@[expose] def quota (mode : Mode) (R m s c : ℕ) : ℝ :=
  let z := (s:ℝ)*c/2^m
  binLoss R z - toll z (2^m)*(c + if mode = .pair then (s:ℝ) else 0)

theorem pair_panel (A : Finset X) (B : Finset Y) (F : X → Y → Word m)
    (a : 0 < Fintype.card X) (b : 0 < Fintype.card Y)
    (e : 2^m * R = Fintype.card X * Fintype.card Y) :
    (2:ℝ)^m * quota .pair R m A.card B.card ≤
    avg (fun τ : Equiv.Perm Y => avg fun π : Equiv.Perm X => ∑ w,
      gap ((A.card:ℝ)*B.card/2^m)
        (∑ x ∈ A, ∑ y ∈ B, cell (fun x y => F x y = w) (π x) (τ y))) := by
  let z := (A.card:ℝ)*B.card/2^m
  let N := (Fintype.card X:ℝ)
  let M := (Fintype.card Y:ℝ)
  let P := fun w x y => F x y = w
  have et : (2:ℝ)^m * R = N * M := by unfold N M; exact_mod_cast e
  have hn : 0 < N := by unfold N; exact_mod_cast a
  have hm : 0 < M := by unfold M; exact_mod_cast b
  have t : z/R = frac A * frac B := by
    unfold z
    rw [← div_mul_eq_div_div]
    change _ = (A.card:ℝ)/N * ((B.card:ℝ)/M)
    rw [div_mul_div_comm,et]
  have cost : toll z (2^m)*((B.card:ℝ)+A.card) =
      (toll z (Fintype.card X) * frac B + toll z (Fintype.card Y) * frac A) * R := by
    change 4*(1+Real.sqrt z)/((2:ℕ)^m:ℕ)*((B.card:ℝ)+A.card) =
      (4*(1+Real.sqrt z)/N*((B.card:ℝ)/M) + 4*(1+Real.sqrt z)/M*((A.card:ℝ)/N))*R
    push_cast
    field_simp
    linear_combination -((B.card:ℝ)+A.card)*et
  have sum : (∑ w, (objects (P w)).card) = Fintype.card (Word m)*R := by
    rw [TV.card,e]
    simp only [obj_size]
    rw [sum_comm]
    have one (x : X) (y : Y) : ∑ w, cell (P w) x y = 1 := by
      rw [sum_eq_single (F x y)]
      · simp [P,cell]
      · intro w _ nw
        simp [P,cell,Ne.symm nw]
      simp
    simp only [show ∀ x, (∑ w, ∑ y, cell (P w) x y) = Fintype.card Y by
      intro x; rw [sum_comm]; simp only [one,sum_const,card_univ,smul_eq_mul,mul_one]]
    simp
  unfold quota
  simp only [ite_true,Avg.sum]
  change (2:ℝ)^m * (binLoss R z - toll z (2^m)*((B.card:ℝ)+A.card)) ≤ _
  rw [binLoss_eq,t,cost]
  conv_lhs => lhs; rw [← TV.card_real m]
  exact balance_err (mul_nonneg (frac_nn A) (frac_nn B))
    ((mul_le_of_le_one_left (frac_nn B) (frac_le A a)).trans (frac_le B b))
    z _ _ sum _ fun w => two_stage (P w) A B a b (z := z) (by unfold z; positivity)

end PolylogExtractors.Shortfall

end

/-! ## Summing the colour estimates at a fixed report -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn

variable {X Y I D E : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D] [Fintype E]
  {R m : ℕ} {size : I → ℕ}

omit [Fintype I] [Fintype D] in
theorem pair_at (x : Steps size ↪ X) (y : D × E ↪ Y) (F : X → Y → Word m)
    (a : 0 < Fintype.card X) (b : 0 < Fintype.card Y)
    (e : 2^m * R = Fintype.card X * Fintype.card Y) (d : D) (i : I) :
    (2:ℝ)^m * quota .pair R m (size i) (Fintype.card E) ≤
      avg (fun τ : Equiv.Perm Y => avg fun π : Equiv.Perm X =>
        due (deal x π) (y.trans τ.toEmbedding) F d i) := by
  let q : E ↪ Y := ⟨fun j => y (d,j),fun _ _ e => (Prod.mk.inj (y.injective e)).2⟩
  have k := pair_panel (univ.map (block x i)) (univ.map q) F a b e
  simp only [card_map,card_univ,Fintype.card_fin,sum_map] at k
  refine k.trans_eq (Avg.cong fun τ => Avg.cong fun π => sum_congr rfl fun w _ => ?_)
  apply congrArg (gap ((size i:ℝ)*Fintype.card E/2^m))
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
  unfold cell
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

omit [Fintype I] [Fintype D] [Fintype Y] in
theorem sum_at (x : Steps size ↪ X) (y : D × Unit ↪ Y) (F : X → Y → Word m)
    (a : 0 < Fintype.card X)
    (e : 2^m * R = Fintype.card X) (d : D) (i : I) :
    (2:ℝ)^m * quota .sum R m (size i) (Fintype.card Unit) ≤
      avg (fun π : Equiv.Perm X => due (deal x π) y F d i) := by
  let z := (size i:ℝ)/2^m
  let N := Fintype.card X
  let p := (size i:ℝ)/N
  have sz : (size i) ≤ N := by simpa [N] using Fintype.card_le_of_embedding (block x i)
  have pr : p ≤ 1 := (div_le_one (by exact_mod_cast a : (0:ℝ) < N)).mpr (by exact_mod_cast sz)
  have h (w : Word m) := sample_set a (univ.map (block x i)) (Urn.count y F d w)
    (by unfold z; positivity : 0 ≤ z)
  simp only [frac,card_map,card_univ,Fintype.card_fin,sum_map,← div_mul_eq_mul_div
    (4*(1+Real.sqrt z))] at h
  have total' := total y F d
  rw [Fintype.card_unit,mul_one,← e,← TV.card m] at total'
  have l := balance_err (show 0 ≤ p by unfold p; positivity) pr z (toll z N) _ total'
    (fun w => avg fun π : Equiv.Perm X =>
      gap z (∑ j, Urn.count y F d w (π (block x i j)))) h
  have et : (2:ℝ)^m * R = N := by exact_mod_cast e
  have rat : p = z/R := by unfold z p; rw [← div_mul_eq_div_div,et]
  have fee : toll z N * R = toll z (2^m) := by
    have hN : (0:ℝ) < N := by exact_mod_cast a
    unfold toll
    push_cast
    rw [div_mul_eq_mul_div,div_eq_div_iff hN.ne' (by positivity)]
    linear_combination (4*(1+Real.sqrt z))*et
  rw [TV.card_real,rat,← binLoss_eq,fee] at l
  simpa only [due,Avg.sum,quota,Mode.sum,Mode.pair,Bool.true_eq_false,ite_false,Fintype.card_unit,
    Nat.cast_one,mul_one,add_zero,z,gap] using! l

end PolylogExtractors.Shortfall

end

/-! ## Finding one pair of supports for all the report classes -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn

variable {X Y I D E : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D] [Fintype E]
  {R m : ℕ} {size : I → ℕ}

/-- Sum corrected shortfalls over classes and outputs, normalized by the number of input pairs. -/
@[expose] def score (mode : Mode) (R m : ℕ) (size : I → ℕ) (E : Type) [Fintype E] :=
  (2:ℝ)^m * (∑ i, quota mode R m (size i) (Fintype.card E)) /
    (Fintype.card (Steps size) * (Fintype.card E:ℝ))

omit [Fintype X] [Fintype Y] in
theorem choose {V : Type} [Fintype V] [Nonempty V] [Nonempty D] (mode : Mode)
    (x : V → Steps size ↪ X) (y : V → D × E ↪ Y)
    (F : X → Y → Word m) (hi : 0 < Fintype.card (Steps size)) (he : 0 < Fintype.card E)
    (h : ∀ d i, (2:ℝ)^m * quota mode R m (size i) (Fintype.card E) ≤
      avg (fun v => due (x v) (y v) F d i)) :
    ∃ v, score mode R m size E ≤
      (∑ d, ∑ i, due (x v) (y v) F d i) / (Fintype.card (Steps size) *
        (Fintype.card (D × E):ℝ)) := by
  obtain ⟨v,hv⟩ := Avg.above (fun v => ∑ d, ∑ i, due (x v) (y v) F d i)
  simp only [Avg.sum] at hv
  have hk : 0 < Fintype.card (D × E) := by rw [Fintype.card_prod]; positivity
  refine ⟨v,(le_div_iff₀ (by positivity)).mpr (le_trans ?_ hv)⟩
  refine le_trans ?_ (sum_le_sum (s := univ) fun d _ => sum_le_sum (s := univ) fun i _ => h d i)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,Fintype.card_prod,Nat.cast_mul]
  unfold score
  field_simp
  exact le_rfl

end PolylogExtractors.Shortfall

end

/-! ## A one-sided observation for every map of the two inputs -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn

variable {n m u R : ℕ}

private theorem pair_choose {X Y I D E : Type} [Fintype X] [Fintype Y] [Fintype I]
    [Fintype D] [Nonempty D] [Fintype E] {size : I → ℕ} (x : Steps size ↪ X)
    (y : D × E ↪ Y) (F : X → Y → Word m) (hi : 0 < Fintype.card (Steps size))
    (he : 0 < Fintype.card E) (a : 0 < Fintype.card X) (b : 0 < Fintype.card Y)
    (e : 2^m * R = Fintype.card X * Fintype.card Y) :
    ∃ (x : Steps size ↪ X) (y : D × E ↪ Y), score .pair R m size E ≤
      (∑ d, ∑ i, due x y F d i) / (Fintype.card (Steps size) * (Fintype.card (D × E):ℝ)) := by
  let L (v : Equiv.Perm Y × Equiv.Perm X) := deal x v.2
  let M (v : Equiv.Perm Y × Equiv.Perm X) := y.trans v.1.toEmbedding
  have test (d : D) (i : I) : (2:ℝ)^m * quota .pair R m (size i) (Fintype.card E) ≤
      avg (fun v => due (L v) (M v) F d i) := by
    rw [Avg.product]
    exact pair_at x y F a b e d i
  obtain ⟨v,h⟩ := choose .pair L M F hi he test
  exact ⟨_,_,h⟩

private theorem sum_choose {X Y I D : Type} [Fintype X] [Fintype I] [Fintype D] [Nonempty D]
    {size : I → ℕ} (x : Steps size ↪ X) (y : D × Unit ↪ Y)
    (F : X → Y → Word m) (hi : 0 < Fintype.card (Steps size))
    (a : 0 < Fintype.card X) (e : 2^m * R = Fintype.card X) :
    ∃ x : Steps size ↪ X, score .sum R m size Unit ≤
      (∑ d, ∑ i, due x y F d i) / (Fintype.card (Steps size) * (Fintype.card (D × Unit):ℝ)) := by
  obtain ⟨v,h⟩ := choose .sum (deal x) (fun _ => y) F hi Fintype.card_pos (sum_at x y F a e)
  exact ⟨_,h⟩

theorem adverse (mode : Mode) (k l : ℕ) (s : Word u → ℕ) (F : Word n → Word n → Word m)
    (a : k ≤ n) (b : l ≤ n) (t : ∑ i, s i = 2^k)
    (c : 2^m * R = 2^n * 2^(Urn.hidden mode n)) :
    ∃ μ ν, ∃ f : Word n → Word u, Source μ k ∧ Source ν l ∧
      (2:ℝ)^m * (∑ i, quota mode R m (s i) (2^(Urn.hidden mode l))) /
        (2^k * 2^(Urn.hidden mode l)) ≤
        adv mode μ ν (fun x _ => f x) F := by
  have v : Fintype.card (Steps s) = 2^k := (rows_card s).trans t
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Steps s) ≤ Fintype.card (Word n) by
      rw [v,TV.card]; exact Nat.pow_le_pow_right (by decide) a)
  have hi : 0 < Fintype.card (Steps s) := by rw [v]; positivity
  have hn : 0 < Fintype.card (Word n) := Fintype.card_pos
  cases mode with
  | false =>
    have w : Fintype.card (Unit × Word l) = 2^l := by simp
    obtain ⟨y⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Unit × Word l) ≤ Fintype.card (Word n) by
        rw [w,TV.card]; exact Nat.pow_le_pow_right (by decide) b)
    obtain ⟨X,Y,g⟩ := pair_choose (R := R) x y F hi Fintype.card_pos hn hn
      (by rw [TV.card]; exact c)
    refine ⟨law X,law Y,lab X,source _ v,source _ w,?_⟩
    let p : Unit × Word u ↪ Word u := ⟨Prod.snd,fun _ _ eq => Prod.ext (Subsingleton.elim _ _) eq⟩
    have q := g.trans (net X Y F (fun a _ => lab X a) p fun i _ => lab_eq _ i)
    simpa only [adv,cond,score,Urn.hidden,TV.card,v,Nat.cast_pow,Nat.cast_ofNat] using! q
  | true =>
    have w : Fintype.card (Word l × Unit) = 2^l := by simp
    obtain ⟨y⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Word l × Unit) ≤ Fintype.card (Word n) by
        rw [w,TV.card]; exact Nat.pow_le_pow_right (by decide) b)
    obtain ⟨j,g⟩ := sum_choose (R := R) x y F hi hn (by simpa [TV.card,Urn.hidden] using c)
    refine ⟨law j,law y,lab j,source _ v,source _ w,?_⟩
    let p : Word l × Word u ↪ Word n × Word u :=
      ⟨fun d => (y (d.1,()),d.2), fun _ _ eq => by
          have v := Prod.mk.inj eq
          exact Prod.ext (Prod.mk.inj (y.injective v.1)).1 v.2⟩
    have q := g.trans (net j y F (fun a b => (b,lab j a)) p
      fun i _ => Prod.ext rfl (lab_eq _ i))
    simpa only [adv,cond,score,Urn.hidden,TV.card,v,Fintype.card_unit,Nat.cast_one,pow_zero,
      Nat.cast_pow,Nat.cast_ofNat] using! q

end PolylogExtractors.Shortfall

end
