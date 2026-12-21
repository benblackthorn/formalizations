module

public import PEChangeCurveShortfall

public section
noncomputable section

/-! # Color deficits with a varying set of unresolved positions -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {I : Type} [Fintype I] {E U : Finset I} {i : I} {d : ℕ}

@[expose] def atom (d : ℕ) : ℝ := 1/2^d

theorem atom_pos (d : ℕ) : 0 < atom d := by unfold atom; positivity

theorem avg_color (r : ℝ) (z : Word d) :
    avg (fun c => (if c = z then 1 else 0)*r) = atom d * r := by
  rw [Avg.mulc]
  simp [avg,atom,Word]

@[expose] def number (E : Finset I) (R : I → Prop) : ℝ :=
  ∑ i ∈ E, hit R i

omit [Fintype I] in
theorem number_mono (R : I → Prop) (b : U ⊆ E) : number U R ≤ number E R :=
  sum_le_sum_of_subset_of_nonneg b fun i _ _ => (hit_bound R i).1

omit [Fintype I] in
theorem number_add [DecidableEq I] (R : I → Prop) (v : i ∉ U) :
    number (insert i U) R = hit R i + number U R :=
  sum_insert v

/-- R marks the positions having the prescribed report. The set U is still genuine. -/
@[expose] def threshold (θ : ℝ) (z : Word d) (U : Finset I) (R : I → Prop)
    (c : I → Word d) :=
  θ*(number univ R * atom d) - number U (fun i => R i ∧ c i = z)

@[expose] def stage (θ : ℝ) (z : Word d) (U : Finset I) (R : I → Prop)
    (c : I → Word d) :=
  gap (threshold θ z U R c) ((number univ R-number U R)*atom d)

@[expose] def slope (θ : ℝ) (z : Word d) (U : Finset I) (i : I)
    (R : I → Prop) (c : I → Word d) :=
  let a := threshold θ z U R c
  let b := (number univ R-number U R-1)*atom d
  if R i then gap (a-1) b - gap a b else 0

theorem stage_start (θ : ℝ) (z : Word d) (R : I → Prop) (c : I → Word d) :
    stage θ z univ R c = pos (threshold θ z univ R c) := by
  rw [stage,sub_self,zero_mul,gap_zero]

theorem stage_end (θ : ℝ) (z : Word d) (R : I → Prop) (c : I → Word d) :
    stage θ z ∅ R c = deficit θ (number univ R*atom d) := by
  have b : 0 ≤ number univ R * atom d :=
    mul_nonneg (sum_nonneg fun i _ => (hit_bound _ i).1) (atom_pos d).le
  simpa [stage,threshold,number] using gap_deficit θ b

end PolylogExtractors.ChangeCurve.Color

end

/-! ## One honest color and its Poisson increment -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {I : Type} [Fintype I] {E U : Finset I} {i : I} {d : ℕ}

variable [DecidableEq I] {θ : ℝ} {z : Word d}

theorem mean_left (v : i ∉ U) (R : I → Prop) (b : R i) :
    0 ≤ (number univ R-number U R-1)*atom d := by
  have l := number_mono R (subset_univ (insert i U))
  rw [number_add R v,hit,ite_eq_left b] at l
  exact mul_nonneg (by linarith) (atom_pos _).le

theorem slope_bound (v : i ∉ U) (R : I → Prop) (c : I → Word d) :
    |slope θ z U i R c| ≤ 1 := by
  dsimp [slope]
  split
  · next b => exact gap_diff _ (mean_left v R b)
  simp

omit [DecidableEq I] in
theorem slope_congr {c c' : I → Word d} (e : ∀ j ∈ U, c j = c' j)
    (R : I → Prop) : slope θ z U i R c = slope θ z U i R c' := by
  have b : threshold θ z U R c = threshold θ z U R c' := by
    unfold threshold
    congr 1
    exact sum_congr rfl fun j b => by simp [hit,e j b]
  simp only [slope,b]

theorem stage_step (θ : ℝ) (z : Word d) (v : i ∉ U) (R : I → Prop)
    (c : I → Word d) :
    stage θ z (insert i U) R c ≤ stage θ z U R c +
      ((if c i = z then 1 else 0) - atom d) * slope θ z U i R c := by
  by_cases h : R i
  · have b := gap_step (threshold θ z U R c) (c i = z) (mean_left (d:=d) v R h) (atom_pos d).le
    rw [show (number univ R-number U R-1)*atom d + atom d =
      (number univ R-number U R)*atom d by ring] at b
    unfold stage slope threshold
    unfold threshold at b
    rw [number_add R v,number_add _ v]
    by_cases j : c i = z
    · simpa [hit,h,j,sub_add_eq_sub_sub,sub_right_comm _ (1:ℝ)] using b
    · simpa [hit,h,j,sub_add_eq_sub_sub,sub_right_comm _ (1:ℝ)] using b
  simp only [stage,threshold,number_add _ v,slope]
  simp [hit,h]

end PolylogExtractors.ChangeCurve.Color

end

/-! ## One group of simultaneous reports and honest colors -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {X Y I J : Type} {n d : ℕ} {T : Wheel n d}

structure Scene (T : Wheel n d) (I J X Y : Type) where
  addr : I → X → Word n
  right : Y → Word n
  f : J → X → Word n
  g : J → Y → Word n
  live : X → Y → Prop
  matchR : (J → Word d) → I → Prop

namespace Scene
variable (q : Scene T I J X Y)

@[expose] def labels (x : X) (y : Y) (i : I) := T.G (q.addr i x + q.right y)
@[expose] def points (x : X) (y : Y) := q.matchR (fun j => T.G (q.f j x + q.g j y))

structure Valid [Fintype I] [Fintype J] (A : Finset X) (B : Finset Y) : Prop where
  left : ∀ i, cap A (q.addr i) T.k
  right : cap B q.right T.k
  room : Fintype.card I + Fintype.card J ≤ T.R
  mask : Screen T.call q.live
  distinct : ∀ x ∈ A, ∀ y ∈ B, q.live x y → Function.Injective (fun i => q.addr i x)
  apart : ∀ x ∈ A, ∀ y ∈ B, q.live x y → ∀ i j, q.f j x + q.g j y ≠ q.addr i x + q.right y

variable [Fintype I] [Fintype J]

@[expose] def step (θ : ℝ) (z : Word d) (U : Finset I) (i : I) (x : X) (y : Y) :=
  if q.live x y then
    ((if q.labels x y i = z then 1 else 0)-atom d) * slope θ z U i (q.points x y) (q.labels x y)
  else 0

@[expose] def cost (θ : ℝ) (z : Word d) (U : Finset I) (x : X) (y : Y) :=
  if q.live x y then stage θ z U (q.points x y) (q.labels x y) else 0

omit [Fintype J] in
theorem cost_step (θ : ℝ) (z : Word d) {U : Finset I} {i : I} (v : i ∉ U) (x : X) (y : Y) :
    q.cost θ z (insert i U) x y ≤ q.cost θ z U x y + q.step θ z U i x y := by
  by_cases r : q.live x y
  · simpa only [cost,step,ite_eq_left r] using stage_step θ z v (q.points x y) (q.labels x y)
  simp [cost,step,r]

end Scene

end PolylogExtractors.ChangeCurve.Color

end

/-! ## Testing the price of a single honest position -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {X Y I J : Type} {n d : ℕ} {T : Wheel n d}

namespace Scene
variable {q : Scene T I J X Y} {A : Finset X} {B : Finset Y}
variable [Fintype I] [Fintype J] [Nonempty X] [Nonempty Y]

theorem Valid.step_bound (h : q.Valid A B) (θ : ℝ) (z : Word d)
    {i : I} {U : Finset I} (v : i ∉ U) :
    |box A B (q.step θ z U i)| ≤ A.card*B.card*(2*T.ε) := by
  let L := {a : I // a ≠ i}
  let f : L ⊕ J → X → Word n := Sum.elim (fun a => q.addr a.val) q.f
  let g : L ⊕ J → Y → Word n := Sum.elim (fun _ => q.right) q.g
  let c (r : L ⊕ J → Word d) (j : I) := if b : j ≠ i then r (.inl ⟨j,b⟩) else 0
  let R (r : L ⊕ J → Word d) := q.matchR (fun j => r (.inr j))
  let u (r : L ⊕ J → Word d) := slope θ z U i (R r) (c r)
  let test (_ : Y) (r : L ⊕ J → Word d) (a : Word d) :=
    (if a = z then 1 else 0)*u r
  have bound (y : Y) (r : L ⊕ J → Word d) : Weight (test y r) := by
    intro a
    unfold test
    split
    · rw [one_mul]
      exact slope_bound v _ _
    simp
  have small : Fintype.card (L ⊕ J) ≤ T.R := by
    rw [Fintype.card_sum]
    exact (Nat.add_le_add_right (Fintype.card_le_of_injective
      (fun a : L => a.val) Subtype.val_injective) _).trans h.room
  apply Hybrid.compare (p:=T.call) (h.left i) h.right T.correct small f g q.live h.mask test bound
  intro x hx y hy
  by_cases a : q.live x y
  · have e : ∀ k, f k x + g k y ≠ q.addr i x + q.right y := by
      rintro (j|j)
      · exact fun he => j.property (h.distinct x hx y hy a (add_right_cancel he))
      exact h.apart x hx y hy a i j
    simp only [step,a,true_and,ite_true]
    erw [ite_eq_left e]
    let r := fun k => T.G (f k x + g k y)
    have eq : u r = slope θ z U i (q.points x y) (q.labels x y) := by
      apply slope_congr
      intro j hj
      have neq : j ≠ i := fun l => v (l ▸ hj)
      simp only [c,dite_eq_left neq]
      rfl
    change _ = (if q.labels x y i = z then 1 else 0)*u r - avg
      (fun a => (if a = z then 1 else 0)*u r)
    rw [avg_color,eq,sub_mul]
  simp [step,a]

end Scene

end PolylogExtractors.ChangeCurve.Color

end

/-! ## The Poisson bound for simultaneous honest colors -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {X Y I J : Type} {n d : ℕ} {T : Wheel n d}

namespace Scene
variable {q : Scene T I J X Y} {A : Finset X} {B : Finset Y}
variable [Fintype I] [Fintype J] [Nonempty X] [Nonempty Y]

theorem Valid.partialCost (h : q.Valid A B) (θ : ℝ) (z : Word d) (U : Finset I) :
    box A B (q.cost θ z U) ≤ box A B (q.cost θ z ∅) +
      U.card*(A.card*B.card*(2*T.ε)) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U v ih =>
    have p := le_trans (le_abs_self _) (h.step_bound θ z v)
    have r : box A B (q.cost θ z (insert i U)) ≤
        box A B (q.cost θ z U) + box A B (q.step θ z U i) := by
      simp only [box,← sum_add_distrib]
      exact sum_le_sum fun x _ => sum_le_sum fun y _ => q.cost_step θ z v x y
    rw [card_insert_of_notMem v,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact r.trans (add_le_add ih p)

@[expose] def point (θ : ℝ) (z : Word d) (P : Prop) (a : Word d) :=
  θ * ((if P then 1 else 0) * atom d) - (if P ∧ a = z then 1 else 0)

omit [Fintype J] [Nonempty X] [Nonempty Y] in
theorem sum_point (θ : ℝ) (z : Word d) (R : I → Prop) (c : I → Word d) :
    (∑ i, point θ z (R i) (c i)) = threshold θ z univ R c := by
  simp only [point,threshold,number,hit,sum_sub_distrib,sum_mul,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : R i ∧ c i = z <;> simp [h]

theorem Valid.poisson (h : q.Valid A B) (θ : ℝ) (z : Word d) :
    box A B (fun x y => if q.live x y then pos (∑ i,
        point θ z (q.points x y i) (q.labels x y i)) else 0) ≤
    box A B (fun x y => if q.live x y then
      deficit θ (number univ (q.points x y)*atom d) else 0)
    + Fintype.card I * (A.card*B.card*(2*T.ε)) := by
  simpa only [box,cost,stage_start,stage_end,card_univ,sum_point] using h.partialCost θ z univ

end Scene

end PolylogExtractors.ChangeCurve.Color

end

/-! ## Tests of a supporting line for the Poisson deficit -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {X Y I J : Type} {n d : ℕ} {T : Wheel n d}

namespace Scene
variable {q : Scene T I J X Y} {A : Finset X} {B : Finset Y}
variable [Fintype I] [Fintype J] [Nonempty X] [Nonempty Y]

theorem Valid.debt (h : q.Valid A B) (θ a b : ℝ) (z : Word d)
    (support : ∀ r, 0 ≤ r → deficit θ r ≤ a + b*r) :
    box A B (fun x y => if q.live x y then Groups.debt a
      (fun i => point θ z (q.points x y i) (q.labels x y i))
      (fun i => b*(hit (q.points x y) i * atom d)) univ else 0) ≤
    Fintype.card I * (A.card*B.card*(2*T.ε)) := by
  have l := h.poisson θ z
  have e (x : X) (y : Y) : deficit θ (number univ (q.points x y) * atom d) ≤
      a + ∑ i, b*(hit (q.points x y) i * atom d) := by
    rw [← mul_sum,← sum_mul]
    exact support _ (mul_nonneg (sum_nonneg fun i _ => (hit_bound _ i).1) (atom_pos _).le)
  refine le_trans ?_ (sub_le_iff_le_add'.mpr l)
  unfold box
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases u : q.live x y
  · simp only [Groups.debt,ite_eq_left u]
    exact sub_le_sub_left (e x y) _
  simp [u]

end Scene

end PolylogExtractors.ChangeCurve.Color

end

/-! ## Pointwise prediction of a prescribed nonfallback index -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

open Mosaic Mosaic.Joint

variable {a p : ℕ}

theorem packed_predict (E : Word n → Finset (Cuts.State a))
    (hp : 1 ≤ a) (w : Word (p*a)) (hw : w ≠ 0)
    (h : ∀ i, Cheap (fun x y => i ∈ E (x+y)) v) :
    Cheap (fun x y => packRows p (E (x+y)) = w) (listCost a v) := by
  by_cases hit : ∃ B : Finset (Cuts.State a), packRows p B = w
  · obtain ⟨B,rfl⟩ := hit
    have b : p ≤ B.card := by
      by_contra g
      exact hw (dite_eq_right g)
    have eq (z : Word n) :
        packRows p (E z) = packRows p B ↔ firstRows p (E z) = firstRows p B := by
      constructor
      · intro f
        have u : p ≤ (E z).card := by
          by_contra g
          exact hw (f.symm.trans (dite_eq_right g))
        rw [firstRows,firstRows,dite_eq_left u,dite_eq_left b,packRows_common u b f]
      · intro f
        rw [← pack_first p (E z),f,pack_first]
    simp only [eq]
    exact first_predict E hp _ (by rw [first_card]; exact min_le_left _ _) h
  have e (B : Finset (Cuts.State a)) : packRows p B ≠ w := fun b => hit ⟨B,b⟩
  simpa [e] using fixed_predicate (n := n) False (listCost a v)

theorem packed_rank {s : ℕ} (z : p*a = s)
    (E : Word n → Finset (Cuts.State a))
    (hp : 1 ≤ a) (w : Word s) (hw : w ≠ 0)
    (h : ∀ i, Cheap (fun x y => i ∈ E (x+y)) v) :
    Cheap (fun x y => Strip.relabel z (packRows p (E (x+y))) = w) (listCost a v) := by
  subst s
  exact packed_predict E hp w hw h

end PolylogExtractors.ChangeCurve.Predict

end
