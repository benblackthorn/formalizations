module

public import PESteps

public section
noncomputable section

/-! # Equality and inequality constraints from separate signs -/

section

open Classical

namespace PolylogExtractors

namespace Tables

open Finset

variable {A X Y I : Type} {n m k d : ℕ}

theorem character (z : ZMod 2) : |Bit.phase z| = 1 := by
  by_cases h : z = 0 <;> simp [Bit.phase,sign,h]

theorem signs [Fintype I] (i j : I) :
    avg (fun f : I → ZMod 2 => Bit.phase (f i)*Bit.phase (f j)) =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [Bit.same,Avg.const,↓reduceIte]
  rw [ite_eq_right h]
  let P := fun f : I → ZMod 2 => Bit.phase (f i)*Bit.phase (f j)
  let t := Equiv.addRight (show I → ZMod 2 from fun k => if i = k then 1 else 0)
  have g (f : I → ZMod 2) : P (t f) = P f * (-1) := by
    have u : Bit.phase 1 = -1 := by simp [Bit.phase,sign]
    simp only [P,t,Equiv.coe_addRight,Pi.add_apply,h,↓reduceIte,add_zero,← Bit.product,u]
    ring
  have l := Avg.reindex t P
  simp only [g,Avg.mulc] at l
  change avg P = 0
  linarith

variable [Fintype X] [Fintype Y] {F : X → Y → ℝ} {a : ℝ}

/-- Control against all separate bounded weights. -/
@[expose] def Rect (F : X → Y → ℝ) (a : ℝ) : Prop :=
  ∀ u v, Weight u → Weight v → |∑ x, ∑ y, u x * v y * F x y| ≤ a

theorem Rect.plain (h : Rect F a) : |∑ x, ∑ y, F x y| ≤ a := by
  simpa using h (fun _ => 1) (fun _ => 1) (fun _ => by simp) (fun _ => by simp)

theorem Rect.eq [Fintype I] (h : Rect F a) (f : X → I) (g : Y → I) :
    Rect (fun x y => if f x = g y then F x y else 0) a := by
  intro u v p q
  let H := fun (t : I → ZMod 2) x y =>
    (u x * Bit.phase (t (f x))) * (v y * Bit.phase (t (g y))) * F x y
  have l (t) : |∑ x, ∑ y, H t x y| ≤ a := by
    apply h
    · exact fun x => by rw [abs_mul,character,mul_one]; exact p _
    · exact fun y => by rw [abs_mul,character,mul_one]; exact q _
  have e := (Avg.abs_le _).trans (Avg.le l)
  simp only [Avg.sum] at e
  refine (le_of_eq ?_).trans e
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have j (t) : H t x y =
      (Bit.phase (t (f x))*Bit.phase (t (g y)))*(u x * v y * F x y) := by
    unfold H
    ring
  simp only [j,Avg.mulc,signs]
  split <;> ring

theorem Rect.ne [Fintype I] (h : Rect F a) (f : X → I) (g : Y → I) :
    Rect (fun x y => if f x ≠ g y then F x y else 0) (2*a) := by
  intro u v p q
  have d := (abs_sub _ _).trans (add_le_add (h u v p q) (h.eq f g u v p q))
  rw [two_mul]
  simp only [← sum_sub_distrib] at d
  refine (le_of_eq ?_).trans d
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases c : f x = g y <;> simp [c]

theorem Rect.avoid {J : Type} [Fintype I] (h : Rect F a) (s : Finset J)
    (f : J → X → I) (g : J → Y → I) :
    Rect (fun x y => if ∀ i ∈ s, f i x ≠ g i y then F x y else 0) (2^s.card*a) := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    have l := ih.ne (f i) (g i)
    refine (show (fun x y => if ∀ j ∈ insert i s, f j x ≠ g j y then F x y else 0) =
      _ from ?_).symm ▸ l
    funext x y
    by_cases r : f i x = g i y <;> simp [r]

end Tables
end PolylogExtractors

end

/-! ## A seed comparison indexed by any finite list -/

section

open Classical

namespace PolylogExtractors

namespace Tables

open Finset

variable {A X Y I : Type} {n m k d : ℕ}

variable [Fintype I] (p : Seed) {G : Word p.n → Word p.d}
    {μ ν : Word p.n → ℝ}

/-- Test on the disclosed input and the main and changed values of the table. -/
@[expose] def changeView (G : Word p.n → Word p.d)
    (f g : I → Word p.n → Word p.n)
    (T : Word p.n → (I → Word p.d) → Word p.d → ℝ)
    (x y : Word p.n) :=
  if ∀ i, f i x + g i y ≠ x+y then
    let w := T y (fun i => G (f i x + g i y))
    w (G (x+y)) - avg w
  else 0

end Tables
end PolylogExtractors

end

/-! ## Testing the distinguished output after separate substitutions -/

section

open Classical

namespace PolylogExtractors

namespace Compression

open Finset Tower

variable {m l j n k d r a p R t u v b : ℕ}

open Shift Replace

open Boxes

variable {s h c L V : ℕ} {μ ν ω : Word n → ℝ}
  {F : Word n → Word n → ℝ} {σ : Word n → Word s} {f g : Changes n r}
  {C : Word l → Word (deg j+deg j) → Word d} {T : Word n → Event r d}

/-- The original input followed by all changes on one side. -/
@[expose] def side (f : Changes n r) (x : Word n) : Bundle r n
  | none => x
  | some i => f i x

/-- The sums on which the algorithm is evaluated. -/
@[expose] def sums (f g : Changes n r) (x y : Word n) := side f x + side g y

/-- The tuple of selector outcomes. -/
@[expose] def choice (σ : Word n → Word s) (f g : Changes n r) (x y : Word n) : Bundle r s :=
  fun i => σ (sums f g x y i)

/-- All input events retained in the test for a fixed selector tuple. -/
@[expose] def keep (σ : Word n → Word s) (f g : Changes n r)
    (o : Bundle r s) (x y : Word n) :=
  choice σ f g x y = o ∧ distinct f g x y

end Compression
end PolylogExtractors

end

/-! ## The estimate with one tuple of selector values fixed -/

section

open Classical

namespace PolylogExtractors

namespace Compression

open Finset Tower

variable {m l j n k d r a p R t u v b : ℕ}

open Shift Replace

open Boxes

variable {s h c L V : ℕ} {μ ν ω : Word n → ℝ}
  {F : Word n → Word n → ℝ} {σ : Word n → Word s} {f g : Changes n r}
  {C : Word l → Word (deg j+deg j) → Word d} {T : Word n → Event r d}

variable {i : ℕ} {E : Word s → Word n → Word (deg i+deg i)}
  {o : Bundle r s} {U V' : Finset (Word n)}

/-- Compression on one side for a fixed selector tuple. -/
@[expose] def firstStage (E : Word s → Word n → Word m) (f : Changes n r)
    (o : Bundle r s) (u : Marks r) (x : Word n) :=
  E (o u) (side f x u)

end Compression
end PolylogExtractors

end

/-! ## The selector avoids heavy output atoms on both sides -/

section

open Classical

namespace PolylogExtractors

namespace Compression

open Finset Tower

variable {m l j n k d r a p R t u v b : ℕ}

open Shift Replace

open Boxes

variable {s h c L V : ℕ} {μ ν ω : Word n → ℝ}
  {F : Word n → Word n → ℝ} {σ : Word n → Word s} {f g : Changes n r}
  {C : Word l → Word (deg j+deg j) → Word d} {T : Word n → Event r d}

variable {E : Word s → Word n → Word m}

theorem gap (a : Source μ k) (E : Word s → Word n → Word m) (t : Word s) (y : Word m) :
    TV.gap (fair s) μ (fun _ _ => 1) (fun t _ => t) E t y =
      fair s t * (marginalLaw μ (E t) y - 1/2^m) := by
  unfold TV.gap
  rw [sum_eq_single t]
  · simp only [↓reduceIte,mul_one,mul_sub,mul_ite,mul_zero,sum_sub_distrib,
      ← sum_mul,← mul_sum,a.2.1]
    simp [marginalLaw,mul_sum,mul_ite]
  · intro z _ h
    simp [h]
  simp

theorem source_mono {q : ℕ} (a : Source μ k) (h : q ≤ k) : Source μ q :=
  ⟨a.1,a.2.1,fun x => (a.2.2 x).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h))⟩

end Compression
end PolylogExtractors

end

/-! ## The score of a single test in the original law -/

section

open Classical

namespace PolylogExtractors

namespace Compression

open Finset Tower

variable {m l j n k d r a p R t u v b : ℕ}

open Shift Replace

open Boxes

variable {s h c L V : ℕ} {μ ν ω : Word n → ℝ}
  {F : Word n → Word n → ℝ} {σ : Word n → Word s} {f g : Changes n r}
  {C : Word l → Word (deg j+deg j) → Word d} {T : Word n → Event r d}

variable {i : ℕ} {E : Word s → Word n → Word (deg i+deg i)} {G : Word n → Word d}

/-- One map on sums, used also on every changed argument. -/
@[expose] def output (i j : ℕ) (σ : Word n → Word s)
    (E : Word s → Word n → Word (deg i+deg i))
    (C : Word l → Word (deg j+deg j) → Word d) (x : Word n) :=
  reply j C x (compress i l (E (σ x) x))

/-- Signed contribution of a pair of inputs. -/
@[expose] def actual (f g : Changes n r) (F : Word n → Word n → ℝ)
    (ω : Word n → ℝ) (T : Word n → Event r d) (G : Word n → Word d) (x y : Word n) :=
  if distinct f g x y then F x y * ω x * contrast (T y) (fun i => G (sums f g x y i)) else 0

end Compression
end PolylogExtractors

end

/-! ## From an event to signed distance with either summand disclosed -/

section

open Classical

namespace PolylogExtractors

theorem TV.event {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U] {d : ℕ}
    (p : X → ℝ) (q : Y → ℝ) (w : X → Y → ℝ) (keep : X → Y → U)
    (out : X → Y → Word d) :
    ∃ A : U → Word d → Prop, TV.score p q w keep out (fun u z =>
      Compression.ind (A u z)) = distance p q w keep out := by
  use fun u z => 0 < TV.gap p q w keep out u z
  rw [score_eq,dist_eq]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z _ => ?_
  unfold Compression.ind
  split
  · next h => rw [mul_one,pos,max_eq_left h.le]
  · next h => rw [mul_zero,pos,max_eq_right (le_of_not_gt h)]

theorem TV.flip {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U] {d : ℕ}
    (p : X → ℝ) (q : Y → ℝ) (w : X → Y → ℝ) (keep : X → Y → U)
    (out : X → Y → Word d) :
    distance p q w keep out = distance q p (fun y x => w x y)
      (fun y x => keep x y) (fun y x => out x y) := by
  unfold distance
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm (p x)]

theorem Low.flip {X Y : Type} [Finite X] [Finite Y] {f : X → Y → ℝ} {v : ℕ} (a : Low f v) :
    Low (fun y x => f x y) v := by
  obtain ⟨Ω,F,p,M,e,w,r,h⟩ := a
  exact ⟨Ω,F,p,fun i => (M i).transpose,e,w,fun i => (Matrix.rank_transpose _).le.trans (r i),
    fun y x => h x y⟩

namespace Compression

open Finset Tower

variable {m l j n k d r a p R t u v b : ℕ}

open Shift Replace

open Boxes

variable {s h c L V : ℕ} {μ ν ω : Word n → ℝ}
  {F : Word n → Word n → ℝ} {σ : Word n → Word s} {f g : Changes n r}
  {C : Word l → Word (deg j+deg j) → Word d} {T : Word n → Event r d}

variable {i : ℕ} {E : Word s → Word n → Word (deg i+deg i)} {G : Word n → Word d}

theorem witness (G : Word n → Word d) (μ ν : Word n → ℝ) (f g : Changes n r)
    (F : Word n → Word n → ℝ) (ω : Word n → ℝ) :
    ∃ T : Word n → Event r d,
      distance μ ν (fun x y => (if distinct f g x y then F x y else 0)*ω x)
        (fun x y => (y,other G f g x y)) (fun x y => G (x+y)) =
      ∑ x, ∑ y, μ x*ν y*actual f g F ω T G x y := by
  obtain ⟨A,h⟩ := TV.event μ ν (fun x y => (if distinct f g x y then F x y else 0)*ω x)
    (fun x y => (y,other G f g x y)) (fun x y => G (x+y))
  refine ⟨fun y t => A (y,t),h.symm.trans ?_⟩
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases q : distinct f g x y
  · simp only [actual,q,↓reduceIte,mul_assoc]
    rfl
  simp [actual,q]

theorem reversed (G : Word n → Word d) (μ ν : Word n → ℝ) (f g : Changes n r)
    (F : Word n → Word n → ℝ) (ω : Word n → ℝ) :
    distance μ ν (fun x y => (if distinct f g x y then F x y else 0)*ω y)
      (fun x y => (x,other G f g x y)) (fun x y => G (x+y)) =
    distance ν μ (fun y x => (if distinct g f y x then F x y else 0)*ω y)
      (fun y x => (x,other G g f y x)) (fun y x => G (y+x)) := by
  rw [TV.flip]
  have E (y x i) : changed f g x y i = changed g f y x i := add_comm _ _
  have U (y x) : distinct f g x y ↔ distinct g f y x := by
    simp only [distinct,E,add_comm x y]
  have H (y x) : other G f g x y = other G g f y x := by
    funext i
    rw [other,other,E]
  simp only [U,H]
  congr 1
  funext y x
  rw [add_comm]

end Compression
end PolylogExtractors

end
