module

public import PEAdvanceFirst
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card

public section
noncomputable section

/-! # Charging the next collection of long outputs -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

/-- The distinguished short answer fails future safety after the earlier tests pass. -/
@[expose] def twoReject (S : X → Finset (Word n)) (J q : ℕ)
    (I K : Finset (Fin r)) (x : X) (y : Y) :=
  let u := (A.report R O (I ∪ K)).atPair x y
  A.answers R O u.1.1 u.1.2 none (U x y) ∈ A.strike R O (S x) J q I K u

theorem two_price (e : Excludes S h μ U) (hp : ∀ x y, 0 ≤ μ x y)
    (he : ∀ x y, μ x y ≠ 0 → R.longLaw (O none) (S x) J q H)
    (hm : A.len + 2*(r+1)*w ≤ l/16) (I K : Finset (Fin r)) :
    mass μ (A.twoReject R O S J q I K) ≤ total μ * (2/(2:ℝ)^H) +
      Fintype.card A.Frame * ((2:ℝ)^d * (1/2^h)) :=
  (A.report R O (I ∪ K)).hit e hp (fun i => A.answers R O i.1.1 i.1.2 none)
    (fun i x => A.strike R O (S x) J q I K i)
    (fun i x y hn => A.strike_bound R O (he x y hn) hm I K i)
    (fun _ _ _ _ h => A.strike_clear R O h)

end Stage

end PolylogExtractors.Comparison

end

/-! ## The two prescriptions agree on the smaller group -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

theorem observed (I K : Finset (Fin r)) (x : X) (y : Y) {j : Fin r} (hj : j ∈ I) :
    ((A.reveal R O I).atPair x y).2 (some j) =
      ((A.report R O (I ∪ K)).atPair x y).1.2 (some j) := by
  let i := A.log.atPair x y
  change mask (A.heads R O i) I (some j) (U x y) =
    A.headsOn R O (I ∪ K) i (some j) (U x y)
  rw [headsOn,mask_val _ hj,mask_val _ (mem_union_left K hj)]

theorem passed {I K : Finset (Fin r)} {x : X} {y : Y}
    (ha : A.accepted R O (S x) J q I K (A.log.atPair x y))
    (ho : ¬ A.oneReject R O S J q I K x y) :
    let u := (A.report R O (I ∪ K)).atPair x y
    A.passes R O (S x) J u.1.1 I K u.1.2 (u.1.2 none) := by
  let i := A.log.atPair x y
  let b := ((A.reveal R O I).atPair x y).2
  let z := A.heads R O i none (U x y)
  have e : A.passes R O (S x) J i I K b z := by
    by_contra he
    apply ho
    change z ∈ A.fault R O (S x) J q I K (i,b)
    rw [fault,ite_eq_left ha]
    exact mem_filter.mpr ⟨mem_univ _,he⟩
  let a := ((A.report R O (I ∪ K)).atPair x y).1.2
  change A.passes R O (S x) J i I K a z
  unfold passes at e ⊢
  rw [A.agrees R O i I (a := b) (b := a) (fun _ hj => A.observed R O I K x y hj)] at e
  exact e

end Stage

end PolylogExtractors.Comparison

end

/-! ## No additional failure arises in changing the record -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

theorem step {I K : Finset (Fin r)} {x : X} {y : Y}
    (ha : A.accepted R O (S x) J q I K (A.log.atPair x y))
    (ho : ¬ A.oneReject R O S J q I K x y)
    (ht : ¬ A.twoReject R O S J q I K x y) :
    (A.advance R O).safe R O (S x) J q ((A.advance R O).log.atPair x y) (I ∪ K) := by
  let u := (A.report R O (I ∪ K)).atPair x y
  let i : A.Frame := (A.advance R O).log.atPair x y
  have hpass := A.passed R O ha ho
  have hgood : Avoid.good (Flat.transpose (O none))
      (A.future R O u.1.1 (I ∪ K) u.2) (cost J (S x)) q
      (R.draw ((A.advance R O).actual x y none)) := by
    by_contra hf
    apply ht
    change (A.advance R O).actual x y none ∈ A.strike R O (S x) J q I K u
    rw [strike]
    split
    · exact mem_filter.mpr ⟨mem_univ _,hf⟩
    next h => exact False.elim (h ⟨ha,hpass⟩)
  have e : ∀ j ∈ I ∪ K, i.2 (some j) = u.2 (some j) :=
    fun _ hj => (A.marked R O (I ∪ K) x y hj).symm
  exact Avoid.mono (A.future_le R O (I ∪ K) i u.2 e) hgood

end Stage

end PolylogExtractors.Comparison

end

/-! ## The cost of one round -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

/-- A history fails if the two guarantees do not both hold. -/
@[expose] def fail (S : X → Finset (Word n)) (J q : ℕ) (I : Finset (Fin r))
    (x : X) (y : Y) : Prop :=
  ¬ A.safe R O (S x) J q (A.log.atPair x y) I

/-- The current history fails safety for at least one of the two rival groups. -/
@[expose] def notReady (S : X → Finset (Word n)) (J q : ℕ)
    (I K : Finset (Fin r)) (x : X) (y : Y) : Prop :=
  ¬ A.accepted R O (S x) J q I K (A.log.atPair x y)

theorem account (hp : ∀ x y, 0 ≤ μ x y) (S : X → Finset (Word n))
    (J q : ℕ) (I K : Finset (Fin r)) :
    mass μ ((A.advance R O).fail R O S J q (I ∪ K)) ≤
      mass μ (A.oneReject R O S J q I K) + mass μ (A.twoReject R O S J q I K) +
        mass μ (A.notReady R O S J q I K) := by
  let E x y := A.oneReject R O S J q I K x y ∨ A.twoReject R O S J q I K x y
  refine le_trans ?_ (add_le_add (mass_charge (A := E) hp (fun _ _ _ h => h)) le_rfl)
  refine mass_charge hp fun x y _ hf => or_iff_not_imp_right.mpr fun h => ?_
  by_contra he
  exact hf (A.step R O (not_not.mp h) (fun h₁ => he (.inl h₁)) (fun h₂ => he (.inr h₂)))

theorem empty_cost (hp : ∀ x y, 0 ≤ μ x y) (S : X → Finset (Word n))
    (J q : ℕ) (K : Finset (Fin r)) :
    mass μ (A.notReady R O S J q ∅ K) ≤ mass μ (A.fail R O S J q K) :=
  mass_mono hp fun _ _ _ h u => h ⟨A.restrict R O u (empty_subset K),u⟩

theorem split_cost (hp : ∀ x y, 0 ≤ μ x y) (S : X → Finset (Word n))
    (J q : ℕ) (I K : Finset (Fin r)) :
    mass μ (A.notReady R O S J q I K) ≤
      mass μ (A.fail R O S J q I) + mass μ (A.fail R O S J q K) :=
  mass_charge hp fun _ _ _ h => or_iff_not_imp_right.mpr fun u e => h ⟨e,not_not.mp u⟩

end Stage

end PolylogExtractors.Comparison

end

/-! ## Sum of the two conditional charges -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

/-- Combined error budget for the prefix and answer tests in one round. -/
@[expose] def allowance (μ : X → Y → ℝ) (H h : ℕ) : ℝ :=
  3 * (total μ * (1/2^H) + 1/2^(h/2))

private theorem combine (x a b : ℝ) (hb : 0 ≤ b) :
    x * (1/a) + b + (x * (2/a) + b) ≤ 3 * (x * (1/a) + b) := by
  rw [show (2:ℝ)/a = 2 * (1/a) by rw [← mul_div_assoc,mul_one]]
  linarith

theorem roll (e : Excludes S h μ U) (hp : ∀ x y, 0 ≤ μ x y)
    (hs : R.shortLaw q H)
    (he : ∀ x y, μ x y ≠ 0 → R.longLaw (O none) (S x) J q H)
    (hm : A.len + 2*(r+1)*w ≤ l/16) (hc : A.room w h) (hw : d ≤ w)
    {I K : Finset (Fin r)} (hI : (2*I.card+1)*d ≤ w/4) :
    mass μ ((A.advance R O).fail R O S J q (I ∪ K)) ≤
      allowance μ H h + mass μ (A.notReady R O S J q I K) := by
  refine (A.account R O hp S J q I K).trans (add_le_add ?_ le_rfl)
  refine (add_le_add (A.one_price R O J e hp hs hI) (A.two_price R O e hp he hm I K)).trans ?_
  refine (add_le_add (add_le_add le_rfl (A.room_prefix hw hc))
    (add_le_add le_rfl (A.room_frame hw hc))).trans ?_
  exact combine _ _ _ (by positivity)

end Stage

end PolylogExtractors.Comparison

end

/-! ## Accounting for the two parts of each rival list -/

section

namespace PolylogExtractors.Comparison
open Finset

/-- A failed test on a small set is charged only once. On a larger set the children are
    disjoint and nonempty, so their `max 1 card` terms sum to the parent's cardinality. -/
theorem error_bound {r b T : ℕ} {δ : ℝ} (hb : 1 ≤ b) (hδ : 0 ≤ δ)
    (x : ℕ → Finset (Fin r) → ℝ)
    (base : ∀ I : Finset (Fin r), I.card ≤ 1 → x 0 I ≤ δ)
    (still : ∀ j, j < T → ∀ I : Finset (Fin r), I.card ≤ capacity b j → x (j+1) I ≤ δ + x j I)
    (advance : ∀ j, j < T → ∀ U V : Finset (Fin r), Disjoint U V → U.Nonempty → V.Nonempty →
      U.card ≤ min (capacity b j) b → V.card ≤ capacity b j →
      x (j+1) (U ∪ V) ≤ δ + (x j U + x j V)) :
    ∀ j ≤ T, ∀ I : Finset (Fin r), I.card ≤ capacity b j →
      x j I ≤ (j+1:ℝ) * (↑(max 1 I.card):ℝ) * δ := by
  intro j
  induction j with
  | zero =>
    intro _ I h
    have hu : I.card ≤ 1 := h
    simpa [max_eq_left hu] using base I hu
  | succ j ih =>
    intro hj I hi
    have hj' : j < T := hj
    have hu : 1 ≤ capacity b j := by have := grows hb j; omega
    by_cases h : I.card ≤ capacity b j
    · refine (still j hj' I h).trans ((add_le_add_right (ih hj'.le I h) _).trans ?_)
      have h₁ : (1:ℝ) ≤ ↑(max 1 I.card) := by exact_mod_cast le_max_left 1 I.card
      rw [Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right h₁ hδ]
    rw [capacity] at hi
    obtain ⟨V,hV,hcard⟩ := exists_subset_card_eq (s := I) (le_of_not_ge h)
    let U := I \ V
    have hc : U.card + V.card = I.card := card_sdiff_add_card_eq_card hV
    have hp : U.Nonempty := card_pos.mp (by omega)
    have hq : V.Nonempty := card_pos.mp (by omega)
    have he : U ∪ V = I := sdiff_union_of_subset hV
    have hstep := advance j hj' U V sdiff_disjoint hp hq (by omega) hcard.le
    rw [he] at hstep
    have h₁ := ih hj'.le U (by omega)
    have h₂ := ih hj'.le V hcard.le
    rw [max_eq_right (show 1 ≤ U.card from card_pos.mpr hp)] at h₁
    rw [max_eq_right (show 1 ≤ V.card from card_pos.mpr hq)] at h₂
    rw [max_eq_right (show 1 ≤ I.card by omega),← hc]
    refine hstep.trans ((add_le_add_right (add_le_add h₁ h₂) _).trans ?_)
    have hh : (1:ℝ) ≤ (U.card:ℝ) + V.card := by exact_mod_cast (show 1 ≤ U.card + V.card by omega)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hh hδ]

end PolylogExtractors.Comparison

end

/-! ## Accumulating the error without duplicating empty lists -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

theorem allowance_nonneg (hp : ∀ x y, 0 ≤ μ x y) :
    0 ≤ allowance μ H h := by
  have ht : 0 ≤ total μ := sum_nonneg fun x _ => sum_nonneg fun y _ => hp x y
  unfold allowance
  positivity

theorem many {T b : ℕ} (hb : 1 ≤ b) (hw : d ≤ w) (hbw : (2*b+1)*d ≤ w/4)
    (e : Excludes S h μ U) (hp : ∀ x y, 0 ≤ μ x y)
    (hs : R.shortLaw q H) (he : ∀ x y, μ x y ≠ 0 → R.longLaw (O none) (S x) J q H)
    (hm : ∀ t < T, (A.iter R O t).len + 2*(r+1)*w ≤ l/16)
    (hc : ∀ t < T, (A.iter R O t).room w h)
    (base : ∀ I : Finset (Fin r), I.card ≤ 1 → mass μ (A.fail R O S J q I) ≤ allowance μ H h)
    (I : Finset (Fin r)) (hi : I.card ≤ capacity b T) :
    mass μ ((A.iter R O T).fail R O S J q I) ≤
      (T+1:ℝ) * (↑(max 1 I.card):ℝ) * allowance μ H h := by
  refine error_bound (T := T) hb (allowance_nonneg hp)
    (fun t K => mass μ ((A.iter R O t).fail R O S J q K)) base ?_ ?_ T le_rfl I hi
  · intro t ht K _
    have h0 : (2*(∅ : Finset (Fin r)).card+1)*d ≤ w/4 := by
      simp only [card_empty,mul_zero,zero_add,one_mul]
      exact (Nat.le_mul_of_pos_left d (Nat.succ_pos (2*b))).trans hbw
    have u := (A.iter R O t).roll R O e hp hs he (hm t ht) (hc t ht) hw (K := K) h0
    rw [empty_union] at u
    exact u.trans (add_le_add le_rfl ((A.iter R O t).empty_cost R O hp S J q K))
  · intro t ht V K _ _ _ hv _
    have le := le_trans hv (min_le_right _ _)
    have size := (Nat.mul_le_mul_right d
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 1)).trans hbw
    exact ((A.iter R O t).roll R O e hp hs he (hm t ht) (hc t ht) hw size).trans
      (add_le_add le_rfl ((A.iter R O t).split_cost R O hp S J q V K))

end Stage

end PolylogExtractors.Comparison

end

/-! ## The failure estimate for the empty list and for every singleton -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Start
variable (K : Word v → Word (p+p) → Word d)
variable (U : X → Y → Word n) (Z : Marks r → Word n →ₗ[𝔽] Word v)
variable (A : X → Marks r → Word p → Word p) (B : Y → Marks r → Word p → Word p)
variable (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

/-- Distinguished keys failing safety against all prefixes and the long read at mark `j` with key
`z`. -/
@[expose] def target (j : Marks r) (J q : ℕ) (s : Finset (Word n)) (z : Word d) :=
  univ.filter fun u => ¬ Avoid.good (Flat.transpose (O none))
    (space Z R O j z) (cost J s) q (R.draw u)

private theorem charge {a b c : ℝ} (hc : 0 ≤ c) :
    a * (2/b) + (a * (1/b) + c) ≤ 3 * (a * (1/b) + c) := by
  rw [show (2:ℝ)/b = 2 * (1/b) by rw [← mul_div_assoc,mul_one]]
  linarith

theorem base (hk : Starts K) (hμ : ∀ x y, 0 ≤ μ x y) (e : Excludes S h μ U)
    (hp : 1 ≤ p) (ht : HasCovers μ S (Z none) p)
    (hd : 2^14*p+4*p+H ≤ d) (hh : v+v+4*p ≤ h/2)
    (he : ∀ x y, μ x y ≠ 0 → R.longLaw (O none) (S x) J q H)
    (hm : (r+1)*v+w ≤ l/16) (I : Finset (Fin r)) (hi : I.card ≤ 1) :
    mass μ ((stage K U Z A B).fail R O S J q I) ≤ Stage.allowance μ H h := by
  obtain ⟨j,hj⟩ := one_mark hi
  let W := primary K U (Z none) (fun x => A x none) (fun y => B y none)
  let D (x : X) (y : Y) := target Z R O j J q (S x) (rival K U Z A B j x y)
  have law (x y) (hx : μ x y ≠ 0) : density (D x y) ≤ 2/(2:ℝ)^H :=
    he x y hx _ ((size Z R O _ _).trans hm)
  have hm' : mass μ ((stage K U Z A B).fail R O S J q I) ≤
      mass μ (fun x y => W x y ∈ D x y) := by
    refine mass_mono hμ fun x y _ hf => mem_filter.mpr ⟨mem_univ _,fun hs => ?_⟩
    exact hf (Avoid.mono (space_contains K U Z A B R O hj x y) hs)
  refine hm'.trans ((hit_bound hμ W D law ?_).trans (charge (c := 1/(2:ℝ)^(h/2))
    (by positivity)))
  exact hk.pair (Z none) (Z j) (fun x => A x none) (fun x => A x j)
    (fun y => B y none) (fun y => B y j) e hμ hp ht hd hh
    (fun x z u => bias (target Z R O j J q (S x) u) z)
    (fun _ _ => bias_le _) (fun _ _ => bias_sum _)

end Start

end PolylogExtractors.Comparison

end
