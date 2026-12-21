module

public import PEAdvanceIter

public section
noncomputable section

/-! # Only the requested rival answers -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- Zero on the initial coordinate and all unrevealed rivals. -/
@[expose] def mask (F : Marks r → Word n →ₗ[𝔽] Word m) (I : Finset (Fin r)) :
    Marks r → Word n →ₗ[𝔽] Word m
  | none => 0
  | some j => if j ∈ I then F (some j) else 0

theorem zero_rows : rows (0 : Word n →ₗ[𝔽] Word d) = ⊥ := by
  have hz : Flat.transpose (0 : Word n →ₗ[𝔽] Word d) = 0 := by
    apply LinearMap.ext
    intro z
    funext j
    change Flat.linear z (0 : Word d) = 0
    exact map_zero _
  rw [rows,hz,LinearMap.range_zero]

theorem mask_rows {F : Marks r → Word n →ₗ[𝔽] Word m} {I : Finset (Fin r)}
    {B : Submodule 𝔽 (Word n)} (h : ∀ j ∈ I, rows (F (some j)) ≤ B)
    (i : Marks r) : rows (mask F I i) ≤ B := by
  cases i with
  | none => rw [mask,zero_rows]; exact bot_le
  | some j =>
    rw [mask]
    split
    next hj => exact h j hj
    · rw [zero_rows]; exact bot_le

theorem mask_val (F : Marks r → Word n →ₗ[𝔽] Word m)
    {I : Finset (Fin r)} {j : Fin r} (hj : j ∈ I) :
    mask F I (some j) = F (some j) := by simp [mask,hj]

theorem hull_agree {B C : Marks r → Word n →ₗ[𝔽] Word m}
    {I : Finset (Fin r)} (h : ∀ j ∈ I, B (some j) = C (some j)) :
    hull B I = hull C I :=
  le_antisymm
    (hull_le.mpr fun j hj => by rw [h j hj]; exact under_hull _ hj)
    (hull_le.mpr fun j hj => by rw [← h j hj]; exact under_hull _ hj)

end PolylogExtractors.Comparison

end

/-! ## The prefix and answer records for one round -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

/-- The first record discloses just the rival prefixes in I. -/
@[expose] def reveal (I : Finset (Fin r)) :=
  A.log.listen fun i => mask (A.heads R O i) I

@[expose] def headsOn (I : Finset (Fin r)) (i : A.Index) :
    Marks r → Word n →ₗ[𝔽] Word d
  | none => A.heads R O i none
  | some j => mask (A.heads R O i) I (some j)

/-- The second record also includes the distinguished prefix, but
only rival values of the short answer. -/
@[expose] def report (I : Finset (Fin r)) :=
  (A.log.listen (A.headsOn R O I)).listen fun i => mask (A.answers R O i.1 i.2) I

theorem marked (I : Finset (Fin r)) (x : X) (y : Y) {j : Fin r} (h : j ∈ I) :
    ((A.report R O I).atPair x y).2 (some j) =
       (A.advance R O).actual x y (some j) := by
  let i := A.log.atPair x y
  let z := U x y
  change mask (A.answers R O i (fun k => A.headsOn R O I i k z)) I (some j) z =
    A.answers R O i (fun k => A.heads R O i k z) (some j) z
  rw [mask_val _ h, answers, answers, headsOn, mask_val _ h]

end Stage

end PolylogExtractors.Comparison

end

/-! ## Testing the next short read before its answer is known -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

/-- Only the old history and the small group of prefixes affect this
space. The distinguished prefix contributes its rows but not its value. -/
@[expose] def extra (i : A.Index) (I : Finset (Fin r)) (b : Bundle r d) :=
  rows (A.heads R O i none) ⊔ hull (A.heads R O i) I ⊔ hull (A.answers R O i b) I

theorem extra_size (i : A.Index) (I : Finset (Fin r)) (b : Bundle r d) :
    Module.finrank 𝔽 (A.extra R O i I b) ≤ (2*I.card+1)*d := by
  have h := (dim_add _ _).trans
    (Nat.add_le_add ((dim_add _ _).trans (Nat.add_le_add (rows_size (A.heads R O i none))
      (dim_hull (A.heads R O i) I))) (dim_hull (A.answers R O i b) I))
  exact h.trans (by rw [Nat.succ_mul,mul_assoc, two_mul]; omega)

theorem agrees (i : A.Index) (I : Finset (Fin r)) {a b : Bundle r d}
    (h : ∀ j ∈ I, a (some j) = b (some j)) :
    A.extra R O i I a = A.extra R O i I b := by
  unfold extra
  congr 1
  exact hull_agree fun j hj => by rw [answers, answers, h j hj]

@[expose] def passes (s : Finset (Word n)) (J : ℕ) (i : A.Index)
    (I K : Finset (Fin r)) (b : Bundle r d) (z : Word d) :=
  Avoid.clear (Flat.transpose (A.words R O i none))
    (A.span R O i K ⊔ A.extra R O i I b) (cost J s) (R.short z)

theorem answer_clear {s : Finset (Word n)} {i : A.Index} {I K : Finset (Fin r)}
    {b : Bundle r d} (e : A.passes R O s J i I K b (b none)) :
    ClearAt (A.answers R O i b none) (A.span R O i K ⊔ A.extra R O i I b) s :=
  clear_of_read e

end Stage

end PolylogExtractors.Comparison

end

/-! ## The two sets of disclosed rows -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

theorem prefix_rows (I : Finset (Fin r)) (i : A.Index × Bundle r d) :
    rows ((A.reveal R O I).map i) ≤ A.span R O i.1 I := by
  refine Log.contained _ _ _ le_sup_left ?_
  exact mask_rows fun j hj =>
    (rows_comp _ R.head).trans ((under_hull (A.words R O i.1) hj).trans le_sup_right)

theorem head_rows (I K : Finset (Fin r)) (i : A.Index) (b : Bundle r d)
    (j : Marks r) : rows (A.headsOn R O (I ∪ K) i j) ≤
      A.span R O i K ⊔ A.extra R O i I b := by
  cases j with
  | none =>
    rw [headsOn]
    exact le_sup_of_le_right (le_sup_of_le_left le_sup_left)
  | some j =>
    rw [headsOn]
    by_cases h : j ∈ I ∪ K
    · rw [mask_val _ h]
      rcases mem_union.mp h with e|e
      · exact le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right
          (under_hull (A.heads R O i) e)))
      · exact le_sup_of_le_left (le_sup_of_le_right
          ((rows_comp _ R.head).trans (under_hull (A.words R O i) e)))
    · rw [mask,ite_eq_right h,zero_rows]
      exact bot_le

theorem report_rows (I K : Finset (Fin r)) (u : (A.Index × Bundle r d) × Bundle r d) :
    rows ((A.report R O (I ∪ K)).map u) ≤
      A.span R O u.1.1 K ⊔ A.extra R O u.1.1 I u.1.2 := by
  unfold report
  refine Log.contained _ _ _ ?_ (mask_rows ?_)
  · refine Log.contained _ _ _ (le_sup_of_le_left le_sup_left) ?_
    exact A.head_rows R O I K u.1.1 u.1.2
  intro j hj
  rcases mem_union.mp hj with e|e
  · exact le_sup_of_le_right (le_sup_of_le_right
      (under_hull (A.answers R O u.1.1 u.1.2) e))
  · exact le_sup_of_le_left (le_sup_of_le_right
      ((rows_comp _ _).trans (under_hull (A.words R O u.1.1) e)))

end Stage

end PolylogExtractors.Comparison

end

/-! ## A larger query space determined without the distinguished key -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

@[expose] def future (i : A.Index) (I : Finset (Fin r)) (b : Bundle r d) :=
  rows (A.log.map i) ⊔ allRows (A.words R O i) ⊔
    hull (fun j => (R.draw (b j)).comp (O j)) I

theorem future_size (i : A.Index) (I : Finset (Fin r)) (b : Bundle r d) :
    Module.finrank 𝔽 (A.future R O i I b) ≤ A.len + 2*(r+1)*w := by
  have hi : I.card ≤ r := by simpa using I.card_le_univ
  refine (dim_add _ _).trans ((Nat.add_le_add
    ((dim_add _ _).trans (Nat.add_le_add (rows_size _) (dim_all _)))
    (dim_hull _ _)).trans ?_)
  rw [mul_assoc 2, two_mul, ← Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right w (hi.trans (Nat.le_succ _))) _

theorem old_rows (u : (A.Index × Bundle r d) × Bundle r d) :
    rows ((A.advance R O).log.map u) ≤
      rows (A.log.map u.1.1) ⊔ allRows (A.words R O u.1.1) := by
  change rows (((A.log.listen (A.heads R O)).listen
    fun i => A.answers R O i.1 i.2).map u) ≤ _
  apply Log.contained
  · exact Log.contained _ _ _ le_sup_left fun j =>
      le_sup_of_le_right ((rows_comp _ _).trans (member_all _ j))
  · exact fun j => le_sup_of_le_right ((rows_comp _ _).trans (member_all _ j))

theorem future_le (I : Finset (Fin r)) (u : (A.Index × Bundle r d) × Bundle r d)
    (b : Bundle r d) (hb : ∀ j ∈ I, u.2 (some j) = b (some j)) :
    (A.advance R O).span R O u I ≤ A.future R O u.1.1 I b := by
  have h : hull (fun j => (R.draw (u.2 j)).comp (O j)) I =
      hull (fun j => (R.draw (b j)).comp (O j)) I :=
    hull_agree fun j hj => by rw [hb j hj]
  exact sup_le_sup (A.old_rows R O u) h.le

end Stage

end PolylogExtractors.Comparison

end

/-! ## The long read after both short tests succeeded -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

abbrev Frame := (A.Index × Bundle r d) × Bundle r d

@[expose] def strike (s : Finset (Word n)) (J q : ℕ)
    (I K : Finset (Fin r)) (u : A.Frame) : Finset (Word d) :=
  if A.accepted R O s J q I K u.1.1 ∧ A.passes R O s J u.1.1 I K u.1.2 (u.1.2 none) then
    univ.filter fun z => ¬ Avoid.good (Flat.transpose (O none))
      (A.future R O u.1.1 (I ∪ K) u.2) (cost J s) q (R.draw z)
  else ∅

theorem strike_bound {s : Finset (Word n)} (e : R.longLaw (O none) s J q H)
    (hm : A.len + 2*(r+1)*w ≤ l/16) (I K : Finset (Fin r)) (u : A.Frame) :
    density (A.strike R O s J q I K u) ≤ 2/(2:ℝ)^H := by
  rw [strike]
  split
  · exact e _ ((A.future_size R O _ _ _).trans hm)
  · simp only [density,card_empty,Nat.cast_zero,zero_div]
    positivity

theorem strike_clear {s : Finset (Word n)} {I K : Finset (Fin r)}
    {u : A.Frame} (e : (A.strike R O s J q I K u).Nonempty) :
    ClearAt (A.answers R O u.1.1 u.1.2 none)
      (rows ((A.report R O (I ∪ K)).map u)) s := by
  rw [strike] at e
  split at e
  next he => exact (A.answer_clear R O he.2).mono (A.report_rows R O I K u)
  · simp at e

end Stage

end PolylogExtractors.Comparison

end

/-! ## Counting possible transcripts -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

theorem frame_card :
    Fintype.card A.Frame = Fintype.card A.Index * 2^((r+1)*d) * 2^((r+1)*d) := by
  change Fintype.card ((A.Index × Bundle r d) × Bundle r d) = _
  rw [Fintype.card_prod,Fintype.card_prod,Compression.size]

@[expose] def room (A : Stage U r d) (w h : ℕ) :=
  ∃ a : ℕ, Fintype.card A.Index ≤ 2^a ∧ a+2*(r+1)*w+d ≤ h/2

theorem price {a m : ℕ} (ha : m ≤ 2^a) (hh : a+d ≤ h/2) :
    (m:ℝ) * ((2:ℝ)^d * (1/2^h)) ≤ 1/(2:ℝ)^(h/2) := by
  have h₁ : (m:ℝ) ≤ 2^a := by exact_mod_cast ha
  rw [← mul_assoc, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity)) ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem room_frame (hw : d ≤ w) (hA : A.room w h) :
    Fintype.card A.Frame * ((2:ℝ)^d * (1/2^h)) ≤ 1/(2:ℝ)^(h/2) := by
  obtain ⟨a,ha,hh⟩ := hA
  apply price (a := a+(r+1)*d+(r+1)*d)
  · rw [frame_card,pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
  have := Nat.mul_le_mul_left (r+1) hw
  rw [mul_assoc 2,two_mul] at hh
  omega

theorem room_prefix (hw : d ≤ w) (hA : A.room w h) :
    Fintype.card (A.Index × Bundle r d) * ((2:ℝ)^d * (1/2^h)) ≤ 1/(2:ℝ)^(h/2) := by
  apply le_trans _ (A.room_frame hw hA)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show Fintype.card (A.Index × Bundle r d) ≤ Fintype.card A.Frame by
    change _ ≤ Fintype.card ((A.Index × Bundle r d) × Bundle r d)
    rw [Fintype.card_prod (A.Index × Bundle r d) (Bundle r d)]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos)

end Stage

end PolylogExtractors.Comparison

end

/-! ## Prescribing exactly the rival words at the last test -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

@[expose] def last : Log U (A.Index × Bundle r w)
    (A.len + Fintype.card (Marks r)*w) :=
  A.log.listen fun i => mask (A.words R O i) univ

theorem last_value (x : X) (y : Y) (j : Fin r) :
    (A.last R O |>.atPair x y).2 (some j) =
      A.words R O (A.log.atPair x y) (some j) (U x y) := by
  change mask (A.words R O (A.log.atPair x y)) univ (some j) (U x y) = _
  rw [mask_val _ (mem_univ j)]

theorem last_clear {i : A.Index × Bundle r w} {s : Finset (Word n)}
    (e : A.safe R O s J q i.1 univ) {E : Word w →ₗ[𝔽] Word m}
    (hi : Function.Injective (Flat.transpose E)) :
    ClearAt (E.comp (A.words R O i.1 none)) (rows ((A.last R O).map i)) s := by
  refine ((clear_of_read e.1).after hi).mono ?_
  exact A.log.contained (fun u => mask (A.words R O u) univ) i le_sup_left
    (mask_rows fun j hj => (under_hull _ hj).trans le_sup_right)

theorem room_last (hm : m ≤ d) (hc : A.room w h) :
    Fintype.card (A.Index × Bundle r w) * ((2:ℝ)^m * (1/2^h)) ≤ 1/(2:ℝ)^(h/2) := by
  obtain ⟨a,ha,hh⟩ := hc
  refine price (a := a+(r+1)*w) ?_ ?_
  · rw [Fintype.card_prod,Compression.size,pow_add]
    exact Nat.mul_le_mul_right _ ha
  rw [mul_assoc 2,two_mul] at hh
  omega

end Stage

end PolylogExtractors.Comparison

end
