module

public import PEThickPrescribe

public section
noncomputable section

/-! # Separating all row and change pairs from the selected original input -/

section

namespace PolylogExtractors.Rate

open Compression

variable {L n r b : ℕ}

/-- Append the row number once, on the left of the addition. -/
@[expose] def tag (j : Fin L) (x : Word n) : Word (n + Nat.clog 2 L) :=
  Fin.append x (Place.word (Nat.clog 2 L) j.val)

/-- Append zeros so addition preserves the other summand’s row tag. -/
@[expose] def pad (L : ℕ) (x : Word n) : Word (n + Nat.clog 2 L) := Fin.append x 0

theorem tag_add (j : Fin L) (x y : Word n) : tag j x + pad L y = tag j (x+y) := by
  funext i
  cases i using Fin.addCases <;>
    simp only [tag,pad,Fin.append_left,Fin.append_right,Pi.add_apply,Pi.zero_apply,add_zero]

theorem tag_inj {j u : Fin L} {x y : Word n} (h : tag j x = tag u y) :
    j = u ∧ x = y := by
  have a := (Fin.appendEquiv n (Nat.clog 2 L)).injective
    (a₁ := (x,Place.word (Nat.clog 2 L) j.val))
    (a₂ := (y,Place.word (Nat.clog 2 L) u.val)) h
  refine ⟨Fin.ext ?_,congrArg Prod.fst a⟩
  have z := congrArg number (congrArg Prod.snd a)
  have bd := Nat.le_pow_clog (by decide : 1 < 2) L
  simp only [Place.number_word, Nat.mod_eq_of_lt (j.isLt.trans_le bd),
    Nat.mod_eq_of_lt (u.isLt.trans_le bd)] at z
  exact z

variable (e : Marks b ≃ Fin L × Marks r)

/-- Attach the row index to each original or substituted left input. -/
@[expose] def left (f : Changes n r) (x : Word n) : Bundle b (n + Nat.clog 2 L) :=
  fun i => tag (e i).1 (side f x (e i).2)

/-- Repeat each right input across rows with zeros in the tag positions. -/
@[expose] def right (g : Changes n r) (y : Word n) : Bundle b (n + Nat.clog 2 L) :=
  fun i => pad L (side g y (e i).2)

theorem separated (he : (e none).2 = none) {f g : Changes n r}
    {x y : Word n} (h : distinct f g x y) (i : Fin b) :
    (left e f x + right e g y) (some i) ≠ (left e f x + right e g y) none := by
  intro same
  simp only [Pi.add_apply,left,right,tag_add] at same
  obtain ⟨row,word⟩ := tag_inj same
  rw [he] at word
  cases h' : (e (some i)).2 with
  | none =>
    exact Option.some_ne_none i (e.injective (Prod.ext row (h'.trans he.symm)))
  | some j =>
    rw [h'] at word
    exact h j word

end PolylogExtractors.Rate

end

/-! ## Summing the answers in each column preserves the comparison -/

section

namespace PolylogExtractors.Rate

open Compression Finset

variable {r b d L : ℕ} (e : Marks b ≃ Fin L × Marks r)

/-- Sum the answers across rows separately for each original or rival position. -/
@[expose] def collapse (u : Bundle b d) : Bundle r d :=
  fun i => ∑ v, u (e.symm (v,i))

/-- Insert the distinguished answer at `none` alongside the rival answers. -/
@[expose] def restore (u : Fin b → Word d) (z : Word d) : Bundle b d
  | none => z
  | some j => u j

/-- Apply the original comparison event to the column sums of the restored bundle. -/
@[expose] def liftEvent (T : Event r d) : Event b d :=
  fun u z => T (fun i => collapse e (restore u z) (some i)) (collapse e (restore u z) none)

private theorem fixed (u : Bundle b d) (z : Word d) {v : Fin L} {i : Marks r}
    (h : (v,i) ≠ e none) :
    restore (fun j => u (some j)) z (e.symm (v,i)) = u (e.symm (v,i)) := by
  have hn : e.symm (v,i) ≠ none :=
    fun a => h (e.symm_apply_eq.mp a)
  cases h' : e.symm (v,i) with
  | none => exact (hn h').elim
  | some _ => rfl

/-- Only the original output changes when the distinguished row is resampled.
    Its other summands induce one translation of the fresh uniform word. -/
theorem contrast_lift (he : (e none).2 = none) (T : Event r d) (u : Bundle b d) :
    contrast (liftEvent e T) u = contrast T (collapse e u) := by
  let v₀ := (e none).1
  let rest := ∑ v ∈ univ.erase v₀, u (e.symm (v,none))
  have hv : (v₀,none) = e none := Prod.ext rfl he.symm
  have full : restore (fun j => u (some j)) (u none) = u := by
    funext i
    cases i <;> rfl
  have same (z : Word d) :
      (fun i => collapse e (restore (fun j => u (some j)) z) (some i)) =
        fun i => collapse e u (some i) := by
    funext i
    refine sum_congr rfl fun v _ => fixed e u z ?_
    intro h
    exact Option.some_ne_none i ((congrArg Prod.snd h).trans he)
  have fresh (z : Word d) :
      collapse e (restore (fun j => u (some j)) z) none = z + rest := by
    unfold collapse
    rw [← add_sum_erase _ _ (mem_univ v₀), hv, Equiv.symm_apply_apply]
    refine congrArg (z + ·) (sum_congr rfl fun v h => fixed e u z ?_)
    exact fun h' => (mem_erase.mp h).1 (congrArg Prod.fst h')
  unfold contrast liftEvent
  rw [full]
  congr 1
  simp only [same, fresh]
  exact Avg.reindex (Equiv.addRight rest)
    (fun z => ind (T (fun i => collapse e u (some i)) z))

end PolylogExtractors.Rate

end

/-! ## A common row for two independently chosen directions -/

section

namespace PolylogExtractors.Directions

open Module (finrank)
local notation "𝔽" => ZMod 2

variable {n m k r s t : ℕ} {ι : Type}

/-- On each subspace, adding a map loses at most its own image dimension. -/
private theorem image_le (U : Submodule 𝔽 (Word n)) (f g : Lin n m) :
    finrank 𝔽 (U.map f) ≤ finrank 𝔽 (U.map (f+g)) + finrank 𝔽 (U.map g) := by
  refine (Submodule.finrank_mono ?_).trans
    (Submodule.finrank_add_le_finrank_add_finrank (U.map (f+g)) (U.map g))
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.mpr ⟨(f+g) x, ⟨x, hx, rfl⟩, -(g x),
    (U.map g).neg_mem ⟨x, hx, rfl⟩, by rw [LinearMap.add_apply, add_neg_cancel_right]⟩

variable {P : Fin r → Lin n m} {M : ι → Lin n m}

/-- If neither selected map has image dimension at least three tenths on
    the opposite space, their sum exceeds six tenths on each space. -/
theorem joint_row (h : DirectionList k P)
    (hbase : ∀ i, ∃ a, M a = P i) (hpairs : ∀ i j, i < j → ∃ a, M a = P i + P j)
    (U V : Submodule 𝔽 (Word n))
    (hu : k ≤ 2 * finrank 𝔽 U) (hv : k ≤ 2 * finrank 𝔽 V) :
    ∃ a, 6*m ≤ 5*(finrank 𝔽 (U.map (M a)) + finrank 𝔽 (V.map (M a))) := by
  obtain ⟨i, hi⟩ := h U hu
  obtain ⟨j, hj⟩ := h V hv
  by_cases h₁ : 3*m ≤ 10*finrank 𝔽 (V.map (P i))
  · obtain ⟨a, ha⟩ := hbase i
    exact ⟨a, by rw [ha]; omega⟩
  by_cases h₂ : 3*m ≤ 10*finrank 𝔽 (U.map (P j))
  · obtain ⟨a, ha⟩ := hbase j
    exact ⟨a, by rw [ha]; omega⟩
  have ne : i ≠ j := by rintro rfl; omega
  have pair : ∃ a, M a = P i + P j := by
    rcases lt_or_gt_of_ne ne with e | e
    · exact hpairs i j e
    rw [add_comm]
    exact hpairs j i e
  obtain ⟨a, ha⟩ := pair
  have left := image_le U (P i) (P j)
  have right := image_le V (P j) (P i)
  rw [add_comm (P j)] at right
  exact ⟨a, by rw [ha]; omega⟩

theorem joint_row_comp (h : DirectionList k P)
    (hbase : ∀ i, ∃ a, M a = P i) (hpairs : ∀ i j, i < j → ∃ a, M a = P i + P j)
    (L : Lin s n) (R : Lin t n)
    (hl : k ≤ 2*finrank 𝔽 L.range) (hr : k ≤ 2*finrank 𝔽 R.range) :
    ∃ a, 6*m ≤ 5*(finrank 𝔽 ((M a).comp L).range + finrank 𝔽 ((M a).comp R).range) := by
  obtain ⟨a, ha⟩ := joint_row h hbase hpairs L.range R.range hl hr
  refine ⟨a, ?_⟩
  rw [LinearMap.range_comp, LinearMap.range_comp]
  exact ha

end PolylogExtractors.Directions

end

/-! ## Large retained pieces have a large original projection -/

section

namespace PolylogExtractors.Directions

open Finset Boxes
open Module (finrank)
local notation "𝔽" => ZMod 2

variable {k n s r : ℕ} {μ : Word n → ℝ} {S : Finset (Word n)}

/-- A translate of a binary space of dimension d contains at most 2^d atoms.
    The half-entropy exponent here is real, including when k is odd. -/
theorem piece_dimension (hμ : Source μ k) (hm : (2:ℝ)^(-(k:ℝ)/2) ≤ wt μ S)
    (U : Submodule 𝔽 (Word n)) (c : Word n) (hu : ∀ x ∈ S, x - c ∈ U) :
    k ≤ 2*finrank 𝔽 U := by
  classical
  let f : S → U := fun x => ⟨x.val - c, hu x x.property⟩
  have inj : Function.Injective f := fun x y e =>
    Subtype.ext (sub_left_inj.mp (show x.val - c = y.val - c from congrArg Subtype.val e))
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := 𝔽), ZMod.card] at hc
  have mass : wt μ S ≤ (2:ℝ)^(finrank 𝔽 U) / 2^k := by
    refine (sum_le_sum (s := S) (fun x _ => hμ.2.2 x)).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have h := (le_div_iff₀ (by positivity)).mp (hm.trans mass)
  rw [← Real.rpow_natCast (2:ℝ) k, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_natCast (2:ℝ) (finrank 𝔽 U), Real.rpow_le_rpow_left_iff (by norm_num)] at h
  exact_mod_cast (show (k:ℝ) ≤ 2*(finrank 𝔽 U : ℝ) by linarith)

end PolylogExtractors.Directions

end

/-! ## Finding the large original direction before selecting a row -/

section

namespace PolylogExtractors.Directions

open Boxes
open Module (finrank)
local notation "𝔽" => ZMod 2

variable {k n b h T : ℕ} {μ : Word n → ℝ} {S : Finset (Word n)} {α : ℝ}

/-- Apply the spread decomposition to the entire tuple. A linear projection
    recovers the initial word, independently of the ordering of the changes. -/
theorem retained_projection (hμ : Source μ k) (hs : 1/(2:ℝ)^h ≤ wt μ S)
    (pos : 0 < α) (cost : α * b + h ≤ (k:ℝ)/2)
    (f : Word n → Word b) (P : Lin b n) (hf : ∀ x, P (f x) = x) :
    ∃ U ⊆ S, (2:ℝ)^(-(k:ℝ)/2) ≤ wt μ U ∧
      ∃ (s : ℕ) (_ : s ≤ b) (E : Lin s b) (_ : Function.Injective E)
        (c : Word b) (a : Word n → Word s),
        (∀ x ∈ U, f x = c + E (a x)) ∧ Spread (cond μ U) a α ∧
          k ≤ 2*finrank 𝔽 (P.comp E).range := by
  obtain ⟨U, sub, bound, s, hsb, E, inj, c, a, eq, spread⟩ :=
    piece f le_rfl pos hμ.1 (lt_of_lt_of_le (by positivity) hs)
  have hm : (2:ℝ)^(-(k:ℝ)/2) ≤ wt μ U := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hs (by positivity)).trans bound)
    rw [one_div, ← Real.rpow_natCast (2:ℝ) h, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  refine ⟨U, sub, hm, s, hsb, E, inj, c, a, eq, spread, piece_dimension hμ hm _ (P c) ?_⟩
  intro x hx
  refine ⟨a x, ?_⟩
  have e := congrArg P (eq x hx)
  rw [hf, map_add] at e
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e.symm))

end PolylogExtractors.Directions

end

/-! ## Peeling the original input tuples before any row is chosen -/

section

open Classical

namespace PolylogExtractors.Directions

open Finset Boxes Compression
open Module (finrank)
local notation "𝔽" => ZMod 2

variable {n r k h : ℕ} {α δ : ℝ} {μ ν : Word n → ℝ}
  {f g : Marks r → Word n → Word n}

/-- Spread in the affine coordinates of a retained input tuple, together
    with the dimension needed to select a projection of its first member. -/
@[expose] def RateRetains (μ : Word n → ℝ) (f : Marks r → Word n → Word n) (α : ℝ) (k : ℕ) :=
  Source μ 0 ∧ ∃ (s : ℕ) (_ : s ≤ Thick.width r n) (L : Lin s (Thick.width r n))
      (c : Word (Thick.width r n)) (a : Word n → Word s),
    (∀ x, 0 < μ x → Thick.packed f x = c + L (a x)) ∧ Spread μ a α ∧
      k ≤ 2*finrank 𝔽 ((Thick.original r n).comp L).range

/-- Pairs of projected rows play no role in the decomposition. -/
theorem rate_peel (p : Source μ k) (hf : f none = id) (pos : 0 < α)
    (cost : α*(Thick.width r n : ℝ) + h ≤ (k:ℝ)/2) (d : 0 ≤ δ)
    (G : Word n → ℝ) (top : ∀ x, G x ≤ 1)
    (test : ∀ P, RateRetains P f α k → ∑ x, P x * G x ≤ δ) (S : Finset (Word n)) :
    (∑ x ∈ S, μ x * G x) ≤ wt μ S * δ + 1/2^h := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : wt μ S ≤ 1/(2:ℝ)^h
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (nn p.1 S) d))
      exact (sum_le_sum fun x _ => mul_le_of_le_one_right (p.1 x) (top x)).trans hs
    have first (x : Word n) : Thick.original r n (Thick.packed f x) = x :=
      (Replace.block_batch (fun i => f i x) none).trans (congrFun hf x)
    obtain ⟨u, sub, floor, s, hsb, L, _, c, a, eq, spread, big⟩ :=
      retained_projection p (le_of_not_ge hs) pos cost _ _ first
    have hu := lt_of_lt_of_le (by positivity) floor
    have ne : u.Nonempty := by
      by_contra! empty
      simp [wt, empty] at hu
    have good : RateRetains (cond μ u) f α k := by
      refine ⟨is_source p.1 hu, s, hsb, L, c, a, ?_, spread, big⟩
      intro x hx
      refine eq x ?_
      by_contra hn
      simp [Boxes.cond, hn] at hx
    have paid := test _ good
    rw [restrict_sum, div_le_iff₀ hu, mul_comm] at paid
    have rest := ih (S \ u) (sdiff_ssubset sub ne)
    have split : wt μ u + wt μ (S \ u) = wt μ S := by
      unfold wt
      rw [add_comm, sum_sdiff sub]
    rw [← split, add_mul, add_assoc]
    have e : (∑ x ∈ u, μ x*G x) + ∑ x ∈ S \ u, μ x*G x = ∑ x ∈ S, μ x*G x := by
      rw [add_comm, sum_sdiff sub]
    rw [← e]
    exact add_le_add paid rest

end PolylogExtractors.Directions

end

/-! ## Moving from original tuples to any ordering of their projected rows -/

section

namespace PolylogExtractors.Directions

open Compression

variable {ι : Type} {n m s r R : ℕ}

theorem row_order [Fintype ι] (v : ι) (h : R+1 = Fintype.card ι * (r+1)) :
    ∃ e : Marks R ≃ ι × Marks r, e none = (v, none) := by
  classical
  have hc : Fintype.card (Marks R) = Fintype.card (ι × Marks r) := by
    rw [Fintype.card_prod, Compression.count, Compression.count, h]
  let b := Fintype.equivOfCardEq hc
  exact ⟨b.trans (Equiv.swap (b none) (v, none)), Equiv.swap_apply_left _ _⟩

/-- Project the indicated member of the original tuple by the indicated row. -/
@[expose] def projected (M : ι → Lin n m) (e : Marks R → ι × Marks r)
    (f : Marks r → Word n → Word n) (j : Marks R) (x : Word n) : Word m :=
  M (e j).1 (f (e j).2 x)

/-- Apply the same operation to a packed tuple. -/
@[expose] def rowMap (M : ι → Lin n m) (e : Marks R → ι × Marks r) :
    Lin (Thick.width r n) (Thick.width R m) :=
  AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk'
    (fun x => Replace.batch fun j => M (e j).1 (Replace.block (e j).2 x))
    (by
      intro x y
      simp only [Replace.block_add, map_add]
      rfl))

variable (M : ι → Lin n m) (e : Marks R → ι × Marks r)

theorem rowMap_block (x : Word (Thick.width r n)) (j : Marks R) :
    Replace.block j (rowMap M e x) = M (e j).1 (Replace.block (e j).2 x) :=
  Replace.block_batch (fun b => M (e b).1 (Replace.block (e b).2 x)) j

theorem rowMap_original {v : ι} (he : e none = (v, none)) (L : Lin s (Thick.width r n)) :
    (Thick.original R m).comp ((rowMap M e).comp L) =
      (M v).comp ((Thick.original r n).comp L) := by
  apply LinearMap.ext
  intro x
  change Replace.block (none : Marks R) (rowMap M e (L x)) = _
  rw [rowMap_block, he]
  rfl

theorem projected_affine {μ : Word n → ℝ} {f : Marks r → Word n → Word n}
    {L : Lin s (Thick.width r n)} {u : Word (Thick.width r n)} {a : Word n → Word s}
    (h : ∀ x, 0 < μ x → Thick.packed f x = u + L (a x)) :
    ∀ x, 0 < μ x → Thick.packed (projected M e f) x =
      rowMap M e u + ((rowMap M e).comp L) (a x) := by
  intro x hx
  rw [LinearMap.comp_apply, ← map_add, ← h x hx]
  change Replace.batch (fun j => M (e j).1 (f (e j).2 x)) =
    Replace.batch (fun j => M (e j).1 (Replace.block (e j).2 (Thick.packed f x)))
  simp only [Thick.packed, Replace.block_batch]

end PolylogExtractors.Directions

end
