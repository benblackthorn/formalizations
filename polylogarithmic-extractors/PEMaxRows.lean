module

public import PESteps

public section
noncomputable section

open PolylogExtractors.Cuts renaming State → LowPart

/-! # Indexing a staggered array -/

section

namespace PolylogExtractors.Stagger

/-- One of 4096 coarse offsets for a row. -/
abbrev High := Fin 4096
/-- A 512-bit symbol stored at one table position. -/
abbrev Letter := Word 512
/-- Row positions accommodating every coarse and fine offset across `M` columns. -/
abbrev Slot (l M : ℕ) := Fin (M + 4096*2^l)
/-- Array of `r` rows of letters with room for staggered reads. -/
abbrev Table (r l M : ℕ) := Fin r → Slot l M → Letter

/-- Number of staggered rows, scaled by 2^40 per unit of `v`. -/
@[expose] def rowCount (v : ℕ) := 2^40 * v

/-- Bits needed to store every letter of the padded table. -/
@[expose] def volume (r l M : ℕ) := r * ((M + 4096*2^l)*512)

variable {l M : ℕ}

/-- The position at offset t in the chosen interval of the row. -/
@[expose] def location (t : Fin M) (c : High) (z : LowPart l) : Slot l M :=
  ⟨t.val + c.val*2^l + z.val, by
    have h := Nat.mul_le_mul_right (2^l) (show c.val+1 ≤ 4096 from c.isLt)
    rw [Nat.succ_mul] at h
    omega⟩

/-- Exclusive upper endpoint of the block at coarse offset `c` and column `t`. -/
@[expose] def endpoint (l : ℕ) (t : Fin M) (c : High) := t.val + (c.val+1)*2^l

theorem location_lt (t : Fin M) (c : High) (z : LowPart l) :
    (location t c z).val < endpoint l t c := by
  dsimp only [location, endpoint]
  rw [Nat.succ_mul]
  omega

theorem location_after (t : Fin M) {c d : High} (h : c < d) (z : LowPart l) :
    endpoint l t c ≤ (location t d z).val := by
  have := Nat.mul_le_mul_right (2^l) (show c.val + 1 ≤ d.val from h)
  dsimp only [location, endpoint]
  omega

theorem location_mono (c : High) (z : LowPart l) {t u : Fin M} (h : t < u) :
    location t c z < location u c z := by
  exact Nat.add_lt_add_right (Nat.add_lt_add_right h _) _

theorem location_inj (t : Fin M) (c : High) : Function.Injective (location (l := l) t c) := by
  intro z z' e
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem high_card : Fintype.card High = 2^12 := by rw [Fintype.card_fin]; decide
theorem letter_card : Fintype.card Letter = 2^512 := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- The sample supplies the array, high offsets and coins.
    The map `pick` converts the coin word into the low offsets. -/
structure Draw (Ω : Type) (r l M d : ℕ) where
  /-- Table of letters associated with each outcome of the experiment. -/
  array : Ω → Table r l M
  /-- Coarse offset selected in each row for the given outcome. -/
  high : Ω → Fin r → High
  /-- Shared random bits driving the walk through the fine offsets. -/
  coins : Ω → Word d
  /-- Fine offset in each row determined by the common walk coins. -/
  pick : Word d → Fin r → LowPart l

namespace Draw

variable {Ω : Type} {r d : ℕ} (a : Draw Ω r l M d)

/-- Position read in row `i` after both offsets and column displacement. -/
@[expose] def index (t : Fin M) (i : Fin r) (x : Ω) :=
  location t (a.high x i) (a.pick (a.coins x) i)

/-- One letter from each row at its shifted position for column `t`. -/
@[expose] def column (t : Fin M) (x : Ω) (i : Fin r) :=
  a.array x i (a.index t i x)

/-- Full sequence of staggered columns strictly before `t`. -/
@[expose] def previous (t : Fin M) (x : Ω) (u : Fin t.val) :=
  a.column ⟨u.val,u.isLt.trans t.isLt⟩ x

/-- In the retained rows the coarse right endpoint is used. All other
rows are revealed completely. -/
@[expose] def mask (s : Finset (Fin r)) (t : Fin M) (x : Ω) (i : Fin r) (j : Slot l M) :=
  i ∉ s ∨ j.val < endpoint l t (a.high x i)

theorem mask_down (s : Finset (Fin r)) (t : Fin M) (x : Ω)
    (i : Fin r) (j k : Slot l M) (h : k < j) : a.mask s t x i j → a.mask s t x i k :=
  Or.imp id (fun u => lt_trans h u)

theorem mask_target (s : Finset (Fin r)) (t : Fin M) (x : Ω) (i : Fin r) :
    a.mask s t x i (a.index t i x) :=
  Or.inr (location_lt _ _ _)

end Draw
end PolylogExtractors.Stagger

end

/-! ## Folded field evaluations and the leaf read -/

section

open Classical

namespace PolylogExtractors
namespace Vertex

open Tower Polynomial

/-- Evaluate remainder rows `u*t` for `0 ≤ t < l`. -/
@[expose] def folded {n : ℕ} (j i l u : ℕ) (z : K j) (x : Word n) : Word (l*deg j) :=
  Strip.pack fun t : Fin l => bits j (eval z (row j i (u*t.val) x))

end Vertex

namespace Readout
open Tower

/-- Multiply the evaluation at the first seed element by the second and keep p bits. -/
@[expose] def leaf {m : ℕ} (j p : ℕ) (r : Word (deg j + deg j)) (x : Word m) :=
  Compression.take p (Compression.last j r * point x (Compression.first j r))

end Readout
end PolylogExtractors

end

/-! ## Linearity and uniform evaluation of a read at a leaf -/

section

namespace PolylogExtractors

open Tower

theorem Readout.leaf_add {m : ℕ} (j p : ℕ) (r : Word (deg j + deg j)) (x y : Word m) :
    leaf j p r (x+y) = leaf j p r x + leaf j p r y := by
  simp only [leaf, point_add, mul_add, Compression.take, map_add, Window.add]

/-- Read the two field elements from the seed, evaluate the data and keep p bits. -/
theorem Program.leaf {X : Type} {n m j p : X → ℕ} {v : X → ℕ → ℕ}
    {r : (x : X) → Word (deg (j x) + deg (j x))} {y : (x : X) → Word (m x)}
    (s : Small n v (fun x => q (j x))) (c : Small n v p) (d : Small n v m)
    (a : Program n v (fun x => number (r x))) (b : Program n v (fun x => number (y x))) :
    Program n v (fun x => number (Readout.leaf (j x) (p x) (r x) (y x))) := by
  have site : Program n v (fun x => encoded (Compression.first (j x) (r x))) :=
    (a.extract s.degree (.const 0)).agree fun _ => (Compression.before _).symm
  have factor : Program n v (fun x => encoded (Compression.last (j x) (r x))) :=
    (a.extract s.degree s.degree).agree fun _ => (Compression.after _).symm
  unfold Readout.leaf Compression.take
  apply extract _ c (.const 0)
  exact mulK s factor (pointK s d site b)

end PolylogExtractors

end

/-! ## A single binary-linear seeded read shared by all columns -/

section

namespace PolylogExtractors.Stagger
open Readout Tower

/-- Seed bits for the field evaluation point and multiplier shared across columns. -/
@[expose] def hashBits (r : ℕ) := deg (level (r*512)) + deg (level (r*512))

/-- Linear seeded read compressing a column of `r` letters to `128 * r` bits. -/
@[expose] def hashColumn (r : ℕ) (seed : Word (hashBits r)) (x : Fin r → Letter) :=
  leaf (level (r*512)) (r*128) seed (Strip.pack x)

theorem hashColumn_add {r : ℕ} (z : Word (hashBits r)) (x y : Fin r → Letter) :
    hashColumn r z (x+y) = hashColumn r z x + hashColumn r z y :=
  leaf_add (level (r*512)) (r*128) z (Strip.pack x) (Strip.pack y)

end PolylogExtractors.Stagger

end

/-! ## The array and its two sources of offset bits -/

section

namespace PolylogExtractors.Stagger

/-- Coarse offsets for all rows together with the shared walk coins. -/
abbrev Deck (r d : ℕ) := (Fin r → High) × Word d
/-- Outcomes specifying the full table and both sources of offset randomness. -/
abbrev World (r l M d : ℕ) := Table r l M × Deck r d

variable {r l M d : ℕ}

/-- Draw letters at offsets specified by the deck and the given picker. -/
@[expose] def tableDraw (M : ℕ) (pick : Word d → Fin r → LowPart l) :
    Draw (World r l M d) r l M d :=
  ⟨Prod.fst, fun x => x.2.1, fun x => x.2.2, pick⟩

end PolylogExtractors.Stagger

end

/-! ## Words split into equal blocks -/

section

namespace PolylogExtractors.Stagger.Walk

/-- Split a word bijectively into `r` consecutive blocks of `b` bits. -/
@[expose] def splitWords (r b : ℕ) : Word (r*b) ≃ (Fin r → Word b) where
  toFun := Strip.unpack
  invFun := Strip.pack
  left_inv := by
    intro x
    funext i
    exact congrArg x (finProdFinEquiv.apply_symm_apply i)
  right_inv := Strip.read

end PolylogExtractors.Stagger.Walk

end

/-! ## A distance guarantee with the seed disclosed -/

section

open Classical

namespace PolylogExtractors.Readout

/-- A statistical guarantee, in distance units. -/
@[expose] def Sound {n s l : ℕ} (E : Word s → Word n → Word l) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ μ, Source μ k → distance (fair s) μ (fun _ _ => 1) (fun r _ => r) E ≤ δ

end PolylogExtractors.Readout

end

/-! ## The mass of heavy atoms in a projected source -/

section

open Classical
namespace PolylogExtractors.Readout

/-- Mark a value if its entire fiber is heavier than the prescribed threshold. -/
@[expose] def Marked {e n m : ℕ} (P : Word e → Word n → Word m) (k b : ℕ) (δ : ℝ) : Prop :=
  ∀ μ, Source μ k → (∑ r, fair e r * ∑ x, μ x *
    (if 1/(2:ℝ)^b < (∑ y, if P r y = P r x then μ y else 0) then 1 else 0)) ≤ δ

end PolylogExtractors.Readout

end

/-! ## Distribution of a uniform word reduced modulo an integer -/

section

open Classical

namespace PolylogExtractors

namespace ListCase

open Finset

variable {v : ListCase} {n d m j s k : ℕ} {a : Bool}

theorem unpack_value (n x : ℕ) : number (unpack n x) = x % (2^n) := by
  have v : unpack n x = Place.word n x := by
    funext i
    simp [unpack,Place.word,Place.get]
  rw [v,Place.number_word]

theorem unpack_iff (m : ℕ) (s : Word n) :
    unpack n m = s ↔ m % 2^n = number s := by
  rw [← unpack_value,Place.inj.eq_iff]

/-- The inputs in a specified residue class. -/
@[expose] def residues (n k j : ℕ) :=
  univ.filter fun z : Word n => number z % k = j

theorem residue_low (u : j < k) (l : k*m ≤ 2^n) : m ≤ (residues n k j).card := by
  let f := fun a => unpack n (j+k*a)
  have r (a : ℕ) (g : a ∈ range m) : number (f a) = j+k*a := by
    have x := Nat.mul_le_mul_left k (show a+1 ≤ m from mem_range.mp g)
    rw [Nat.mul_succ] at x
    exact (unpack_value _ _).trans (Nat.mod_eq_of_lt (by omega))
  rw [← card_range m]
  refine card_le_card_of_injOn f ?_ ?_
  · intro a ha
    have y := r a ha
    simp [residues,y,Nat.mod_eq_of_lt u]
  intro a ha b hb e
  have z := congrArg number e
  rw [r a ha,r b hb] at z
  exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel z)

theorem residue_high (u : 0 < k) (l : 2^n ≤ k*m) :
    (residues n k j).card ≤ m := by
  rw [← card_range m]
  refine card_le_card_of_injOn (fun x => number x/k) ?_ ?_
  · intro a _
    rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul u,mul_comm]
    exact (Place.number_bound a).trans_le l
  intro a ha b hb e
  have x := (mem_filter.mp ha).2
  have y := (mem_filter.mp hb).2
  apply Place.inj
  exact (Nat.mod_add_div (number a) k).symm.trans
    ((congrArg₂ (·+·) (x.trans y.symm) (congrArg (k*·) e)).trans (Nat.mod_add_div _ _))

theorem residue_exact (u : j < k) (l : k*m = 2^n) :
    (residues n k j).card = m :=
  le_antisymm (residue_high (by omega) l.ge) (residue_low u l.le)

theorem residue_bits (u : j < 2^d) (l : d ≤ n) :
    (residues n (2^d) j).card = 2^(n-d) :=
  residue_exact u (by rw [← pow_add,Nat.add_sub_of_le l])

theorem residue_near (u : j < k) :
    |((residues n k j).card:ℝ) / 2^n - 1/k| ≤ 1/2^n := by
  have a : 0 < k := by omega
  have b := residue_low u (Nat.mul_div_le (2^n) k)
  have c := residue_high (j := j) a (Nat.lt_mul_div_succ (2^n) a).le
  have y : k * (residues n k j).card ≤ 2^n+k := by
    have r := Nat.mul_le_mul_left k c
    rw [Nat.mul_succ] at r
    have w := Nat.mul_div_le (2^n) k
    omega
  have z : 2^n ≤ k*(residues n k j).card+k := by
    have r := Nat.mul_le_mul_left k b
    have w := Nat.lt_mul_div_succ (2^n) a
    rw [Nat.mul_succ] at w
    omega
  have w : (k:ℝ) * (residues n k j).card ≤ 2^n + k := by exact_mod_cast y
  have l : (2:ℝ)^n ≤ k * ((residues n k j).card:ℝ) + k := by exact_mod_cast z
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [w,l]

end ListCase
end PolylogExtractors

end

/-! ## Choosing a representative edge for each vertex -/

section

open Classical

namespace PolylogExtractors

namespace Tables

open Finset

variable {A X Y I : Type} {n m k d : ℕ}

/-- The largest score on each nonempty fiber suffices for a one-sided comparison. -/
theorem representatives [Nonempty A] [Fintype X] [DecidableEq X]
    (S : Finset A) (π : A → X) (w : A → ℝ) :
    ∃ σ : X → A, (∀ a ∈ S, σ (π a) ∈ S ∧ π (σ (π a)) = π a) ∧
      ∑ a ∈ S, w a ≤ ∑ x, ((S.filter (fun a => π a = x)).card:ℝ)*w (σ x) := by
  let M := fun x => S.filter fun a => π a = x
  have t (x : X) : ∃ u : A, (M x).Nonempty → u ∈ M x ∧ ∀ a ∈ M x, w a ≤ w u := by
    by_cases h : (M x).Nonempty
    · obtain ⟨u,v,r⟩ := exists_max_image (M x) w h
      exact ⟨u,fun _ => ⟨v,r⟩⟩
    exact ⟨Classical.arbitrary A,fun h' => (h h').elim⟩
  choose σ r using t
  refine ⟨σ,fun a ha => mem_filter.mp (r _ ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩).1,?_⟩
  rw [← sum_fiberwise S π w]
  refine sum_le_sum fun x _ => ?_
  change ∑ a ∈ M x, w a ≤ ((M x).card:ℝ)*w (σ x)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun a ha => (r x ⟨a,ha⟩).2 a ha

theorem cap [Fintype X] [DecidableEq X] (S : Finset A) (π : A → X) {B : ℝ} (p : 0 < (S.card:ℝ))
    (b : ∀ x, ((S.filter (fun a => π a = x)).card:ℝ) ≤ B) (l : (2:ℝ)^k * B ≤ S.card) :
    Source (fun x => ((S.filter (fun a => π a = x)).card:ℝ) / S.card) k := by
  refine ⟨fun _ => by positivity,?_,fun x => ?_⟩
  · rw [← sum_div]
    have h := sum_fiberwise S π (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    rw [h,div_self p.ne']
  rw [div_le_div_iff₀ p (by positivity),one_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (b x) (by positivity)).trans l

theorem bound [Nonempty A] [Fintype X] [DecidableEq X] (S : Finset A) (π : A → X)
    {B L : ℝ} (p : 0 ≤ B) (u : 0 ≤ L) (w : A → ℝ)
    (b : ∀ x, ((S.filter (fun a => π a = x)).card:ℝ) ≤ B)
    (h : ∀ a ∈ S, |w a| ≤ 1)
    (v : ∀ (μ : X → ℝ), Source μ k → ∀ σ : X → A,
      (∀ x, μ x ≠ 0 → σ x ∈ S ∧ π (σ x) = x) → |∑ x, μ x * w (σ x)| ≤ L) :
    |∑ a ∈ S, w a| ≤ 2^k*B + S.card*L := by
  rcases le_or_gt (S.card:ℝ) (2^k*B) with r|r
  · have e := (abs_sum_le_sum_abs w S).trans (sum_le_sum h)
    simpa using e.trans (by simpa using r.trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg S.card) u)) : (∑ _ ∈ S, (1:ℝ)) ≤ _)
  let μ := fun x => ((S.filter (fun a => π a = x)).card:ℝ)/S.card
  have g : 0 < (S.card:ℝ) := lt_of_le_of_lt (by positivity) r
  have a : Source μ k := cap S π g b r.le
  have t (σ : X → A) (e : ∀ a ∈ S, σ (π a) ∈ S ∧ π (σ (π a)) = π a) :
      |∑ x, ((S.filter (fun a => π a = x)).card:ℝ)*w (σ x)| ≤ S.card * L := by
    have j := v μ a σ (by
      intro x hx
      by_cases l : (S.filter (fun a => π a = x)).Nonempty
      · obtain ⟨u,w'⟩ := l
        obtain ⟨f,rfl⟩ := mem_filter.mp w'
        exact e u f
      exact (hx (by simp [μ,not_nonempty_iff_eq_empty.mp l])).elim)
    simp only [μ,div_mul_eq_mul_div,← sum_div,abs_div,abs_of_pos g] at j
    rw [mul_comm]
    exact (div_le_iff₀ g).mp j
  refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ (2:ℝ)^k*B by positivity))
  obtain ⟨σ,s,c⟩ := representatives S π w
  obtain ⟨τ,o,d⟩ := representatives S π (fun x => -w x)
  simp only [mul_neg,sum_neg_distrib] at d
  exact abs_le.mpr ⟨(abs_le.mp (t τ o)).1.trans (neg_le_neg_iff.mp d),
    c.trans (abs_le.mp (t σ s)).2⟩

end Tables
end PolylogExtractors

end
