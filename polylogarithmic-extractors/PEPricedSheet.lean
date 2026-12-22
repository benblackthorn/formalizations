module

public import PEMatchedBinomial

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → bit

/-! # A simultaneous comparison for each weight on the disclosure -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
open Fresh MultiShift
variable {p : Plan} {Y : Type} [Fintype Y]

/-- Weighted binomial moments of suffix counts through order 2ᵗ approximate independent sampling
within 2^(−35A). -/
@[expose] def Profile (p : Plan) (q : ℕ) (D : Y → Input p m → Prop) :=
  ∀ j : ℕ, j ≤ 2^p.t → ∀ g : Y → ℝ, Weight g →
    |avg (fun y => g y * avg (fun z => ((count q (D y) z).choose j:ℝ))) -
      avg (fun y => g y * (((2^p.b:ℕ).choose j:ℝ) * avg (fun x => bit (D y x))^j))| ≤
      1/2^(35*p.A)

theorem profile (hp : p.Valid) (D : Y → Input p m → Prop)
    (tests : ∀ (I : Finset (Suffix p)), I.card ≤ 2^p.t → ∀ g : Y → ℝ, Weight g →
      |avg (fun y => g y * avg (fun z => ∏ i ∈ I, bit (D y (pull p q z i)))) -
        avg (fun y => g y * avg (fun x => bit (D y x)) ^ I.card)| ≤ 1/2^(47*p.A)) :
    Profile p q D := by
  intro j hj g hg
  rw [products,powers,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have H (s : Finset (Suffix p)) (hs : s ∈ univ.powersetCard j) :
      |avg (fun y => g y * avg (fun z => ∏ i ∈ s, bit (D y (pull p q z i)))) -
        avg (fun y => g y * avg (fun x => bit (D y x)) ^ j)| ≤ 1/2^(47*p.A) := by
    have e := (mem_powersetCard.mp hs).2
    have h := tests s (e.trans_le hj) g hg
    rw [e] at h
    exact h
  refine (sum_le_sum H).trans ?_
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,TV.card]
  exact (mul_le_mul_of_nonneg_right (pairs_cost hp hj) (by positivity)).trans
    (History.Schedule.scaled_fee (by omega))

end PolylogExtractors.Matched

end

/-! ## The binomial moment law with arbitrary class and disclosure weights -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

open MultiShift Fresh
variable {p : Plan} {u ρ : ℕ}

theorem pair_law {r : ℕ} (e : p.d+r=n) (h : Weave r n (q*p.L) m)
    (hp : p.Valid) (hm : m ≤ 2*p.n) (hL : p.L ≤ p.n) (hq : 1 ≤ q)
    (hk : fee p ρ ≤ q*p.L) {P : Word n → Word n → Prop}
    (hf : ClassTest ρ u (fun x y => bit (P x y))) (hu : u ≤ p.b) :
    Profile p q (fun _ : Word 0 => fun z : Input p m =>
      P (glue e z.1 (first h z.2)) (second h z.2)) := by
  apply profile hp
  intro I hi g hg
  apply test_avg hg
  intro y
  have hh := pair_test e h hp hm hL hq hk hf hu hi
  unfold pairRow at hh
  exact hh

theorem sum_law (e : p.d+m=n) (Y : Word l ↪ Word n)
    (hp : p.Valid) (hm : m ≤ 2*p.n) (hL : p.L ≤ p.n) (hq : 1 ≤ q)
    (h : q*p.L+q*p.L ≤ m) (hk : fee p ρ+(n-(q*p.L+q*p.L)) ≤ l)
    {P : Word n → Word n → Prop}
    (hf : ClassTest ρ u (fun x y => bit (P x y))) (hu : u ≤ p.b) :
    Profile p q (fun y (z : Input p m) => P (glue e z.1 z.2+Y y) (Y y)) := by
  apply profile hp
  intro I hi g hg
  have hh := sum_test e Y hp hm hL hq h hk hf hu hi hg
  unfold sumRow at hh
  exact hh

end PolylogExtractors.Matched

end

/-! ## Space available for the dense permutation -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Border
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

/-- Dimension and entropy requirements with moment order H a positive multiple of four. -/
structure Permit (p : CellCase) (m : Mode) : Prop where
  n : 1 ≤ p.n
  one : p.k₁ ≤ p.n
  two : p.k₂ ≤ p.n
  four : 4 ≤ p.H
  dvd : 4 ∣ p.H
  space : 2^72 * permCost p m ≤ p.small

theorem budget_match (p : MultiShift.Plan) (h : p.Valid) (ρ : ℕ) :
    Matched.fee p ρ + 4*p.L ≤ 2^72*((ρ+1)^2*p.M) := by
  have hv : 1 ≤ (ρ+1)^2 := one_le_pow₀ (Nat.le_add_left _ _)
  have hL : p.L ≤ (ρ+1)^2*p.L := Nat.le_mul_of_pos_left _ hv
  let c : ℕ := 4096*196^2*1000
  have he : Matched.fee p ρ = c*((ρ+1)^2*p.L) := by
    unfold Matched.fee c; ring
  rw [he]
  calc
    _ ≤ (c+4)*((ρ+1)^2*p.L) := by rw [Nat.add_mul];omega
    _ ≤ (c+4)*((ρ+1)^2*(2^32*p.M)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ h.L_le)
    _ = ((c+4)*2^32)*((ρ+1)^2*p.M) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

namespace Permit
variable (h : Permit p m)
include h

theorem valid : (plan p m).Valid := plan_valid h.four m

theorem small : Matched.fee (plan p m) p.ρ + 4*(plan p m).L ≤ p.small :=
  (budget_match _ h.valid p.ρ).trans h.space

theorem retained : p.u+p.r ≤ p.small := by
  have hh := h.small
  have hx := ((plan p m).d_low.trans (plan p m).d_le_L)
  have he : p.u+p.r ≤ (plan p m).b :=
    Nat.add_le_add_right (Nat.le_add_left _ _) _
  omega

theorem field : 4*(plan p m).L ≤ p.n :=
  (Nat.le_add_left _ _).trans (h.small.trans ((min_le_left _ _).trans h.one))

end Permit

end PolylogExtractors.JointCells

end

/-! ## Cutting the blocks and accounting for the unmatched bits -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Border
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

/-- Number of first-word bits left after removing the `d`-bit header, zero if `d ≥ n`. -/
@[expose] def left (p : CellCase) (m : Mode) := p.n - (plan p m).d
/-- Bits after the header, including all n further bits for pairs. -/
@[expose] def bulk (p : CellCase) (m : Mode) :=
  left p m + (match m with | .pair => p.n | .sum => 0)
/-- First-word bits consumed per block pair, L for pairs and 2L for sums. -/
@[expose] def unitBits (p : CellCase) (m : Mode) :=
  (plan p m).L * (match m with | .pair => 1 | .sum => 2)
/-- Number of complete block pairs fitting after the header. -/
@[expose] def blocks (p : CellCase) (m : Mode) :=
  left p m / unitBits p m

namespace Permit
variable (h : Permit p m)
include h

theorem input_eq : (plan p m).d + left p m = p.n :=
  Nat.add_sub_of_le ((plan p m).d_le_L.trans (by have := h.field;omega))

theorem output_eq : (plan p m).addr + bulk p m = p.length m p.r := by
  have hu : (plan p m).b + (plan p m).addr + left p m = p.n := h.input_eq
  have e : (plan p m).b = suffix p m := rfl
  rw [e] at hu
  have h₁ := h.one
  have h₂ := h.two
  cases m <;>
    simp only [suffix,Context.lack,Disclosure.ambient,Context.available,cond] at hu <;>
    simp only [bulk,Context.length,Context.available,cond] <;> omega

omit h in
theorem whole : blocks p m * unitBits p m ≤ left p m ∧
    left p m < blocks p m * unitBits p m + unitBits p m := by
  have hh : 0 < unitBits p m := Nat.mul_pos (plan p m).L_pos (by cases m <;> decide)
  exact ⟨Nat.div_mul_le_self _ _, by
    have hi := Nat.mod_lt (left p m) hh
    have he := Nat.mod_add_div (left p m) (unitBits p m)
    rw [Nat.mul_comm] at he
    unfold blocks
    omega⟩

theorem many : 1 ≤ blocks p m := by
  have hw : unitBits p m ≤ (plan p m).L*2 :=
    Nat.mul_le_mul_left _ (by cases m <;> decide)
  have h₁ := h.field
  have h₂ := (plan p m).d_le_L
  have ht := h.input_eq
  apply Nat.div_pos (by omega)
  exact Nat.mul_pos (plan p m).L_pos (by cases m <;> decide)

end Permit

end PolylogExtractors.JointCells

end

/-! ## A full field block for every rank test -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Border
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

namespace Permit
variable (h : Permit p m)
include h

theorem short : bulk p m ≤ 2*(plan p m).n := by
  have he := h.input_eq
  change bulk p m ≤ 2*p.n
  cases m <;> simp only [bulk] <;> omega

theorem fits : (plan p m).L ≤ p.n := by have := h.field; omega

omit h in
theorem see (p : CellCase) (m : Mode) : p.u ≤ (plan p m).b :=
  (Nat.le_add_left _ _ : p.u ≤ p.toContext.lack m).trans (Nat.le_add_right _ _)
end Permit

/-- Length in bits of each of the two matched block sequences. -/
abbrev half (p : CellCase) (m : Mode) := blocks p m * (plan p m).L

theorem whole_pair (p : CellCase) :
    half p .pair ≤ left p .pair ∧ left p .pair < half p .pair + (plan p .pair).L := by
  simpa only [unitBits,Nat.mul_one] using (Permit.whole (p:=p) (m:=.pair))

theorem weave_ok (p : CellCase) :
    Matched.Weave (left p .pair) p.n (half p .pair) (bulk p .pair) :=
  ⟨(whole_pair p).1,(whole_pair p).1.trans (Nat.sub_le _ _),rfl⟩

theorem paid_pair (h : Permit p .pair) :
    Matched.fee (plan p .pair) p.ρ ≤ half p .pair := by
  have ht := h.small.trans ((min_le_left _ _).trans h.one)
  have := (plan p .pair).d_le_L
  have := h.input_eq
  have := (whole_pair p).2
  omega

theorem whole_sum (p : CellCase) :
    half p .sum + half p .sum ≤ bulk p .sum ∧
    bulk p .sum < half p .sum + half p .sum + ((plan p .sum).L+(plan p .sum).L) := by
  simpa only [unitBits, Nat.mul_add, Nat.mul_two,bulk,Nat.add_zero,half] using
    (Permit.whole (p:=p) (m:=.sum))

theorem paid_sum (h : Permit p .sum) :
    Matched.fee (plan p .sum) p.ρ + (p.n-(half p .sum + half p .sum)) ≤ p.k₂ := by
  have ht := h.small.trans (min_le_right _ _)
  have := (plan p .sum).d_le_L
  have he : (plan p .sum).d + bulk p .sum = p.n := h.input_eq
  have := (whole_sum p).2
  omega

end PolylogExtractors.JointCells

end

/-! ## All numerical input fields are small -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Border
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

theorem H_le_size (p : CellCase) (m : Mode) : p.H ≤ size p m :=
  ((Nat.le_mul_of_pos_right _ (bits_one p m)).trans
    (Nat.le_mul_of_pos_right _ (layers_pos p m))).trans (Nat.le_add_left _ _)

theorem size_pos (p : CellCase) (m : Mode) : 0 < size p m := by
  unfold size scale
  omega

theorem Permit.bounds (h : Permit p m) :
    p.u ≤ p.n ∧ p.ρ ≤ p.n ∧ p.r ≤ p.n ∧ p.H ≤ p.n := by
  have hx : p.small ≤ p.n := (min_le_left _ _).trans h.one
  have ht := h.retained.trans hx
  have hz : (p.ρ+1)^2 * size p m ≤ p.n :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^72)).trans (h.space.trans hx)
  have hv : p.ρ+1 ≤ (p.ρ+1)^2 := Nat.le_self_pow (by decide) _
  have h₀ := hv.trans ((Nat.le_mul_of_pos_right _ (size_pos p m)).trans hz)
  have h₁ := (H_le_size p m).trans
    ((Nat.le_mul_of_pos_left _ (show 0 < (p.ρ+1)^2 by positivity)).trans hz)
  omega

end PolylogExtractors.JointCells

end

/-! ## Finite model accuracy including exact interpolation -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Border
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

theorem bounded_price (A : Obs p) (m : Mode) (h : 4 ≤ p.H) (sharp : Bool)
    (hh : sharp = true → min (volume p m) (128*2^p.r) ≤ p.H) :
    avg (fun x : p.Trial m =>
      binPrice (volume p m) p.H sharp (mean A x.1)) / load p ≤
      Profile p m + margin sharp p.H (load p) := by
  refine group A m (binPrice (volume p m) p.H sharp) ?_
  intro z hz
  have ht : (↑(2^p.r:ℕ):ℝ) = load p := by simp [load]
  unfold Profile
  rw [← ht] at hz ⊢
  exact finite_average (by positivity) (by omega) (one_le_pow₀ (by decide)) hz sharp hh

theorem Bounded.curve {Z : p.Trial m → ℕ} (d : Bounded p m A Z)
    (h : 4 ≤ p.H) (hd : 4 ∣ p.H) (sharp : Bool)
    (hh : sharp = true → min (volume p m) (128*2^p.r) ≤ p.H) :
    deficit A Z ≤ Profile p m + fee sharp p.H (load p) := by
  have ht : sharp = true → p.H < volume p m → 8 ≤ p.H := by
    intro e hr
    have h₁ := hh e
    have h₂ : 0 < 2^p.r := by positivity
    omega
  have s := fun x : p.Row m => finite_series (volume_pos p m) h hd (bits_one p m)
    (mean_bounds A x).1 (volume_mean A x) (volume_fit h m) sharp ht
  have h₀ := transfer (keep := fun _ => True) (Z := Z) (r := Prod.fst)
    (target := fun x j => ((volume p m).choose j:ℝ) * (mean A x / volume p m)^j)
    (e:=(1:ℝ)/2^(35*(p.H*bits p m)))
    (cost := fun x => binPrice (volume p m) p.H sharp (mean A x))
    (z := fun x => mean A x) s (fun x _ => d.bound x)
    (fun j hj w hw => by simpa only [↓reduceIte] using d.moment j hj w hw)
  simp only [↓reduceIte] at h₀
  have ht₀ := zero_le_one.trans (load_one p)
  have ht' := div_le_div_of_nonneg_right h₀ ht₀
  rw [add_div] at ht'
  have hb := (div_le_div_of_nonneg_right
    (bill (min_le_left p.H (volume p m)) (bits_one p m) le_rfl) ht₀).trans
      (normalized (by omega : 1 ≤ p.H) (load_one p)).1
  unfold deficit
  simp only [target_eq]
  have he := ht'.trans (add_le_add (bounded_price A m h sharp hh) hb)
  have hv := loose h sharp
  unfold allowance at hv
  linarith only [he,hv,show 0 ≤ 1/(2^p.H*√(load p)) by positivity]

end PolylogExtractors.JointCells

end

/-! ## The table read by a short-suffix permutation -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.Sheet
open Matched Fresh
variable {p : CellCase} {m : Mode} {A : Obs p}

/-- Permutation inputs consisting of a header and the remaining data. -/
abbrev U (p : CellCase) (m : Mode) := Input (plan p m) (bulk p m)
/-- Address and bulk retained after discarding the permutation suffix. -/
abbrev V (p : CellCase) (m : Mode) := Kept (plan p m) (bulk p m)
/-- Disclosure words encoding the second support index for sums and nothing for pairs. -/
abbrev T (p : CellCase) (m : Mode) := Word (p.disclosed m)
/-- Assignment of a permutation input to each pair of support indices. -/
abbrev Draw (p : CellCase) (m : Mode) := Point p → U p m

/-- Permutation inputs arising from points with observation i and disclosure tag t. -/
@[expose] def cell (d : Draw p m) (A : Obs p) (i : Word p.u) (t : T p m)
    (x : U p m) : Prop :=
  ∃ w : Point p, row m A w = (t,i) ∧ d w = x

/-- Identify each output word with its retained address and bulk. -/
@[expose] def names (h : Permit p m) : Answer p m ≃ V p m :=
  layout h.output_eq

/-- Apply the matched permutation, drop the suffix and pack the retained coordinates into one
output word. -/
@[expose] def out (h : Permit p m) (v : U p m) : Answer p m :=
  (names h).symm (Matched.push (plan p m) (blocks p m) v).1

/-- Count suffixes whose inverse images belong to the trial's observation and disclosure class. -/
@[expose] def Hits (d : Draw p m) (A : Obs p) (h : Permit p m)
    (z : p.Trial m) : ℕ :=
  count (blocks p m) (cell d A z.1.2 z.1.1) (names h z.2)

/-- The disclosed tag and permutation input jointly determine the support indices. -/
@[expose] def Good (d : Draw p m) : Prop :=
  Function.Injective fun w => (p.tag m w.2,d w)

theorem test {X Y : Type} [Fintype X] [Fintype Y] {D : X → Prop}
    (f : X → Y) (inj : ∀ x x', D x → D x' → f x = f x' → x = x') (g : Y → ℝ) :
    ∑ y, bit (∃ x, D x ∧ f x = y) * g y = ∑ x, bit (D x) * g (f x) := by
  classical
  simp only [bit,ite_mul,one_mul,zero_mul,← sum_filter]
  symm
  apply sum_bij (fun x _ => f x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,x,(mem_filter.mp hx).2,rfl⟩
  · intro x hx x' hx'
    exact inj x x' (mem_filter.mp hx).2 (mem_filter.mp hx').2
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (mem_filter.mp hy).2
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  intro x _
  rfl

end PolylogExtractors.JointCells.Sheet

end
