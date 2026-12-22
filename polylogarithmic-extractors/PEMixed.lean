module

public import PEName

public section
noncomputable section

/-! # Uniformity of a projected block of the affine law -/

section

open Classical

namespace PolylogExtractors

namespace Replace

open Finset

variable {X Y : Type} {μ : X → ℝ} {ν : Y → ℝ} {s : Finset X} {u : Finset Y}
  {b : Finset X × Finset Y} {t h ℓ k l m j N r : ℕ} {W : X → Y → Word t}

open Fourier Shift

variable {F : Word m → Word l} {S : Set (Word l)}

theorem cancellation (a : Plain F) (s : S ⊆ Set.range F) (e : hull S = Set.univ)
    {r : Word l} (b : r ≠ 0) :
    ∑ x, phase r (F x) = 0 := by
  by_contra h
  have fixed (u : Word m) : phase r (F u-F 0) = 1 := by
    have m := Equiv.sum_comp (Equiv.addRight u) (fun x => phase r (F x))
    change (∑ x, phase r (F (x+u))) = _ at m
    simp_rw [a _ u,sum_input,← sum_mul] at m
    exact mul_left_cancel₀ h (m.trans (mul_one _).symm)
  have z (w : Word l) (hw : w ∈ S) : phase r w = phase r (F 0) := by
    obtain ⟨x,rfl⟩ := s hw
    calc
      _ = phase r (F (0+x)) := by rw [zero_add]
      _ = _ := by rw [a,sum_input,fixed,mul_one]
  have k (w : Word l) : phase r w = phase r (F 0) :=
    (show w ∈ hull S from e.symm ▸ Set.mem_univ _) r _ z
  have t := sum_word r
  rw [ite_eq_right b] at t
  simp_rw [k] at t
  rw [sum_const,nsmul_eq_mul,mul_eq_zero] at t
  rcases t with g|g
  · exact (by positivity : (0:ℝ) < Fintype.card (Word l)).ne' g
  rcases signs r (F 0) with i|i <;> simp [i] at g

theorem uniform (a : Plain F) (s : S ⊆ Set.range F) (e : hull S = Set.univ)
    (z : Word l) : marginalLaw (fair m) F z = fair l z := by
  let R := Fintype.card (Word l)
  have pos : 0 < (R:ℝ) := by unfold R; positivity
  apply mul_left_cancel₀ pos.ne'
  have ht (x : Word m) :
      (R:ℝ)*(if F x = z then fair m x else 0) =
        (1/(2:ℝ)^m)*∑ r, phase r (F x)*phase r z := by
    rw [orth]
    unfold R fair
    split <;> ring
  have d : (∑ r, (∑ x, phase r (F x))*phase r z) = (2:ℝ)^m := by
    rw [sum_eq_single (0 : Word l)]
    · simp [phase,sign]
    · exact fun r _ b => by rw [cancellation a s e b,zero_mul]
    · simp
  have m₁ : (R:ℝ)*marginalLaw (fair m) F z =
      (1/(2:ℝ)^m)*∑ x, ∑ r, phase r (F x)*phase r z := by
    unfold marginalLaw
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro x _
    convert ht x using 2
    split <;> simp_all only
  rw [m₁,sum_comm]
  simp_rw [← sum_mul]
  rw [d,fair,show (R:ℝ) = 2^l from TV.card_real _]
  field_simp

end Replace
end PolylogExtractors

end

/-! ## Packing maps of sums into blocks -/

section

open Classical

namespace PolylogExtractors

namespace Replace

open Finset

variable {X Y : Type} {μ : X → ℝ} {ν : Y → ℝ} {s : Finset X} {u : Finset Y}
  {b : Finset X × Finset Y} {t h ℓ k l m j N r : ℕ} {W : X → Y → Word t}

variable {I : Type} [Fintype I]

theorem block_add (i : I) (x y : Word (Fintype.card I*l)) :
    block i (x+y) = block i x+block i y := rfl

@[simp] theorem block_batch (f : I → Word l) (i : I) : block i (batch f) = f i := by
  simp [batch,block,Strip.read]

/-- Evaluate each map on the sum of its two labels. -/
@[expose] def table (Q : I → Word m → Word l) (A : I → X → Word m)
    (B : I → Y → Word m) (x : X) (y : Y) :=
  batch fun i => Q i (A i x + B i y)

end Replace
end PolylogExtractors

end

/-! ## A signed test of one output with the other answers retained -/

section

open Classical

namespace PolylogExtractors

namespace Replace

open Finset

variable {X Y : Type} {μ : X → ℝ} {ν : Y → ℝ} {s : Finset X} {u : Finset Y}
  {b : Finset X × Finset Y} {t h ℓ k l m j N r : ℕ} {W : X → Y → Word t}

variable [Fintype X] [Fintype Y]

theorem signed {Z : Type} [Fintype Z] (p : X → ℝ) (q : Y → ℝ)
    (f : X → Y → ℝ) (view : X → Y → Z) (G : X → Y → Word t)
    {T : Z → Word t → ℝ} (a : ∀ v z, |T v z| ≤ 1) :
    |TV.score p q f view G T| ≤ 2 * distance p q f view G := by
  rw [TV.score_eq,distance,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro v _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro z _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (a v z)

end Replace
end PolylogExtractors

end

/-! ## Uniformity of a requested prefix -/

section

open Classical

namespace PolylogExtractors

namespace Compression

open Finset Tower

variable {m l j n k d r a p R t u v b : ℕ}

open Shift Replace

theorem count (r : ℕ) : Fintype.card (Marks r) = r+1 := by simp [Marks]

theorem size (r l : ℕ) : Fintype.card (Bundle r l) = 2^((r+1)*l) := by
  simp only [Bundle,Fintype.card_fun,count,Word,ZMod.card,Fintype.card_fin,← pow_mul]
  rw [mul_comm]

theorem pad (b : l ≤ m) : Function.Injective (window (n := l) m 0) := by
  intro x y e
  funext i
  have h := congrFun e (i.castLE b)
  simpa only [window,Fin.val_castLE,zero_add,Window.get] using h

theorem prefix_law {U : Word m → Word l} (a : Plain U)
    (h : ∀ z, marginalLaw (fair m) U z = fair l z) (u : p ≤ l) :
    ∀ z, marginalLaw (fair m) (fun i => window p 0 (U i)) z = fair p z := by
  have e : Function.Surjective U := by
    intro y
    by_contra c
    have b (x) : U x ≠ y := fun v => c ⟨x,v⟩
    have z := h y
    simp only [marginalLaw,b,↓reduceIte,sum_const_zero,fair] at z
    exact (by positivity : 0 < (1:ℝ)/2^l).ne z
  refine uniform (a.added (fun x y => Window.add x y _ _)) (S := Set.univ) ?_ ?_
  · exact Set.univ_subset_iff.mpr (Set.range_eq_univ.mpr ((Window.onto u).comp e))
  exact Set.eq_univ_of_forall fun z _ _ h => h z (Set.mem_univ _)

theorem moved {X Y : Type} [Fintype X] [Fintype Y] (μ : X → ℝ)
    (f : X → Y) (g : Y → ℝ) :
    ∑ x, μ x*g (f x) = ∑ y, marginalLaw μ f y*g y := by
  simp only [marginalLaw,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (f := fun y x => if f x = y then μ x*g y else 0)]
  simp

end Compression
end PolylogExtractors

end

/-! ## Bounded test contrasts against a fresh word -/

section

open Classical

namespace PolylogExtractors

namespace Compression

open Finset Tower

variable {m l j n k d r a p R t u v b : ℕ}

open Shift Replace

/-- Boolean tests on the competing outputs and one additional output. -/
abbrev Event (r d : ℕ) := (Fin r → Word d) → Word d → Prop

/-- Subtract the expectation with a fresh independent distinguished word. -/
@[expose] def contrast (T : Event r d) (y : Bundle r d) :=
  ind (T (fun i => y (some i)) (y none)) - avg fun z => ind (T (fun i => y (some i)) z)

theorem unit (P : Prop) : 0 ≤ ind P ∧ ind P ≤ 1 := by
  unfold ind
  split <;> norm_num

theorem bounded (T : Event r d) (y : Bundle r d) : |contrast T y| ≤ 1 := by
  unfold contrast
  have u := unit (T (fun i => y (some i)) (y none))
  have g := fun z => unit (T (fun i => y (some i)) z)
  have e := Avg.nonneg (fun z => (g z).1)
  have h := Avg.le (fun z => (g z).2)
  rw [abs_le]
  constructor <;> linarith

end Compression
end PolylogExtractors

end

/-! ## Replacing each count indicator at the prescribed probability -/

section

namespace PolylogExtractors.Ordered.Prescribed
open Finset Classical Compression

variable {X : Type} [Fintype X] {j n d : ℕ} (π : ℝ)

/-- Before the cut use the actual equation. From the cut onward use its prescribed mean. -/
@[expose] def pick (s : Word d) (t : ℕ) (q : Fin n) (z : Word d) : ℝ :=
  if q.val < t then ind (z = s) else π

/-- The unchanged factors, as a function only of the competing outputs. -/
@[expose] def remain (s : Word d) (k : Fin (j+1)) (z : Fin j → Word d) :=
  ∏ i, pick π s k.val (k.succAbove i) (z i)

theorem rest_bdd (hπ : 0 ≤ π ∧ π ≤ 1) (s : Word d) (k : Fin (j+1)) (z : Fin j → Word d) :
    0 ≤ remain π s k z ∧ remain π s k z ≤ 1 := by
  have h (i) : 0 ≤ pick π s k.val (k.succAbove i) (z i) ∧
      pick π s k.val (k.succAbove i) (z i) ≤ 1 := by
    unfold pick
    split
    · exact Compression.unit _
    exact hπ
  exact ⟨prod_nonneg fun i _ => (h i).1,prod_le_one₀ (fun i _ => (h i).1)
    fun i _ => (h i).2⟩

/-- The coefficient left by replacing a single equation. -/
@[expose] def delta (s : Word d) (k : Fin (j+1)) (z : Fin j → Word d) (b : Word d) :=
  remain π s k z * (ind (b = s) - π)

/-- The mixed count with replacement mean π at cut t. -/
@[expose] def mix (P : Finset X) (s : Word d) (β : X → Word d) (n t : ℕ) :=
  total P (fun u : Fin n → X => ∏ i, pick π s t i (β (u i)))

theorem start_tilt (P : Finset X) (s : Word d) (β : X → Word d) (n : ℕ) :
    mix π P s β n 0 = (P.card.descFactorial n:ℝ)*π^n := by
  simp only [mix,pick,Nat.not_lt_zero,↓reduceIte,prod_const,card_univ,Fintype.card_fin,
    constant]

theorem finish_tilt (P : Finset X) (s : Word d) (β : X → Word d) (n : ℕ) :
    mix π P s β n n = ((P.filter fun x => β x = s).card.descFactorial n : ℝ) := by
  rw [mix,← filtered]
  congr 1
  funext u
  simp only [pick,Fin.isLt,↓reduceIte]
  by_cases h : ∀ i, β (u i) = s
  · simp [ind,h]
  rw [ite_eq_right h]
  obtain ⟨i,e⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (by simp [ind,e])

omit [Fintype X] in
theorem factor (s : Word d) (β : X → Word d) (k : Fin (j+1)) (x : X)
    (u : Fin j → X) (t : ℕ) (a : k.val ≤ t) (b : t ≤ k.val+1) :
    (∏ i, pick π s t i (β ((k.insertNth (α := fun _ => X) x u) i))) =
      pick π s t k (β x) * remain π s k (β ∘ u) := by
  rw [Fin.prod_univ_succAbove _ k,Fin.insertNth_apply_same]
  congr 1
  apply prod_congr rfl
  intro i _
  have e := mt (Fin.ext (a := k.succAbove i) (b := k)) (k.succAbove_ne i)
  simp only [Fin.insertNth_apply_succAbove,Function.comp_apply,pick,
    show (k.succAbove i).val < t ↔ (k.succAbove i).val < k.val by omega]

theorem increment_tilt (P : Finset X) (s : Word d) (β : X → Word d) (k : Fin (j+1)) :
    mix π P s β (j+1) (k.val+1) - mix π P s β (j+1) k.val =
      ∑ x, ∑ u : Fin j → X, if x ∈ P ∧ valid P u ∧ ∀ i, u i ≠ x then
        delta π s k (β ∘ u) (β x) else 0 := by
  rw [mix,mix,Ordered.split _ k,Ordered.split _ k,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  split
  · rw [factor π _ _ _ _ _ _ (by omega) le_rfl,factor π _ _ _ _ _ _ le_rfl (by omega)]
    simp only [pick,Nat.lt_succ_self,lt_self_iff_false,↓reduceIte,delta]
    ring
  simp

end PolylogExtractors.Ordered.Prescribed

end

/-! ## Uniform replacement of a seed equation -/

section

namespace PolylogExtractors.Ordered
open Finset Classical Compression

variable {X : Type} [Fintype X] {j d : ℕ}

/-- Multiply earlier seed indicators and later uniform probabilities, omitting position `k`. -/
@[expose] def rest (s : Word d) (k : Fin (j+1)) (z : Fin j → Word d) :=
  Prescribed.remain (1/(2:ℝ)^d) s k z

theorem rest_bdd (s : Word d) (k : Fin (j+1)) (z : Fin j → Word d) :
    0 ≤ rest s k z ∧ rest s k z ≤ 1 :=
  Prescribed.rest_bdd (1/(2:ℝ)^d)
    ⟨by positivity,(div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))⟩ s k z

/-- Contribution of replacing the uniform probability at `k` by its actual seed indicator. -/
@[expose] def diff (s : Word d) (k : Fin (j+1)) (z : Fin j → Word d) (b : Word d) :=
  rest s k z * (ind (b = s) - 1/(2:ℝ)^d)

/-- Count ordered distinct tuples using seed equations before `t` and uniform probabilities
thereafter. -/
@[expose] def mixed (P : Finset X) (s : Word d) (β : X → Word d) (n t : ℕ) :=
  Prescribed.mix (1/(2:ℝ)^d) P s β n t

theorem start (P : Finset X) (s : Word d) (β : X → Word d) (n : ℕ) :
    mixed P s β n 0 = (P.card.descFactorial n:ℝ)/((2:ℝ)^d)^n := by
  rw [mixed,Prescribed.start_tilt,div_pow,one_pow,mul_one_div]

theorem finish (P : Finset X) (s : Word d) (β : X → Word d) (n : ℕ) :
    mixed P s β n n = ((P.filter fun x => β x = s).card.descFactorial n : ℝ) :=
  Prescribed.finish_tilt (1/(2:ℝ)^d) P s β n

theorem increment (P : Finset X) (s : Word d) (β : X → Word d) (k : Fin (j+1)) :
    mixed P s β (j+1) (k.val+1) - mixed P s β (j+1) k.val =
      ∑ x, ∑ u : Fin j → X, if x ∈ P ∧ valid P u ∧ ∀ i, u i ≠ x then
        diff s k (β ∘ u) (β x) else 0 :=
  Prescribed.increment_tilt (1/(2:ℝ)^d) P s β k

end PolylogExtractors.Ordered

end
