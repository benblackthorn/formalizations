module

public import Mathlib.Data.Nat.Sqrt
public import PEDirectionRowIndex
import PEJointCellsSteps

public section
noncomputable section

/-! # Reusing a computed list on the extended register file -/

section

namespace PolylogExtractors.Directions

variable {A : ℕ} {m r : DirectionCase A → ℕ}

theorem read_n (r : DirectionCase A → ℕ) :
    Program (fun z : CallsFor r => z.1.n) callArgs (fun z => z.1.n) :=
  .load (.const 0) (Bounded.self (fun z : CallsFor r => z.1.n)).fits

theorem read_k (r : DirectionCase A → ℕ) :
    Program (fun z : CallsFor r => z.1.n) callArgs (fun z => z.1.k) :=
  .load (.const 1) ((Bounded.self (fun z : CallsFor r => z.1.n)).of_le
    (f := fun z => z.1.k) (fun z => z.1.hkn)).fits

theorem read_param (r : DirectionCase A → ℕ)
    (p : Program (fun i : DirectionCase A => i.n) listArgs m) :
    Program (fun z : CallsFor r => z.1.n) callArgs (fun z => m z.1) := by
  refine p.runComputed (fun z : CallsFor r => z.1) (.self _) 2 ?_ ?_
  · intro j
    match j with
    | 0 => exact read_n r
    | 1 => exact read_k r
    | j+2 => exact .const 0
  · intro z j hj
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hj
    rfl

theorem pairRows_program (P : (i : DirectionCase A) → Fin (r i) → Lin i.n (m i))
    (pm : Small (fun i : DirectionCase A => i.n) listArgs m)
    (pr : Small (fun i : DirectionCase A => i.n) listArgs r) (hp : Computed P) :
    Computed (r := fun i => tri (r i)) (fun i => pairRows (P i)) := by
  let L := fun i => tri (r i)
  let n := fun z : CallsFor L => z.1.n
  let v := callArgs (r := L)
  have sm : Small n v (fun z => m z.1) := ⟨read_param L pm.p, pm.b.pull Sigma.fst⟩
  have sr : Small n v (fun z => r z.1) := ⟨read_param L pr.p, pr.b.pull Sigma.fst⟩
  have bz : Bounded n (fun z => z.2.1.val) :=
    (sr.b.mul sr.b).of_le fun z => z.2.1.isLt.le.trans (tri_bounds _).2
  have pz : Program n v (fun z => z.2.1.val) := .load (.const 2) bz.fits
  refine eval_pairRows (fun z : CallsFor L => P z.1) (fun z => z.2.1)
    (fun z => z.2.2) sm sr pz ?_
  intro j pj
  refine Program.runComputed hp (fun z : CallsFor L => ⟨z.1, j z, z.2.2⟩) (.self _) 4 ?_ ?_
  · intro k
    match k with
    | 0 => exact read_n L
    | 1 => exact read_k L
    | 2 => exact pj
    | 3 => exact .load (.const 3) ((Bounded.self n).word fun z => z.2.2)
    | k+4 => exact .const 0
  · intro z k hk
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl

end PolylogExtractors.Directions

end

/-! ## The rate-branch directions, including all distinct-index sums -/

section

open Module

namespace PolylogExtractors.Directions

theorem width_le {n k r m : ℕ} {P : Fin r → Lin n m}
    (h : DirectionList k P) (hk : k ≤ n) : m ≤ 2*n := by
  have e : finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Word n)) = n := by
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨j,hj⟩ := h ⊤ (by omega)
  have a := Submodule.finrank_map_le (P j) (⊤ : Submodule (ZMod 2) (Word n))
  omega

theorem paired_bounds {n k r m C : ℕ}
    (hkn : k ≤ n) (hm : n*k^C ≤ m*(2*n)^C) (hr : 1 ≤ r) (hb : r*k^C ≤ (2*n)^C) :
    n*k^(C+C) ≤ m*(2*n)^(C+C) ∧ 1 ≤ tri r ∧ tri r * k^(C+C) ≤ (2*n)^(C+C) := by
  have a := Nat.pow_le_pow_left (show k ≤ 2*n by omega) C
  simp only [pow_add]
  refine ⟨?_, hr.trans (tri_bounds r).1, ?_⟩
  · rw [← Nat.mul_assoc, ← Nat.mul_assoc m]
    exact Nat.mul_le_mul hm a
  calc
    _ ≤ (r*r) * (k^C * k^C) := Nat.mul_le_mul_right _ (tri_bounds r).2
    _ = (r * k^C) * (r * k^C) := mul_mul_mul_comm _ _ _ _
    _ ≤ _ := Nat.mul_le_mul hb hb

theorem extend_pairs (h : LinearDirections) : PairDirections := by
  obtain ⟨A, C, ha, hc, m, r, sizes, pm, pr, P, good, hp⟩ := h
  let n := fun i : DirectionCase A => i.n
  have bm : Bounded n m :=
    ((Bounded.const 2).mul (Bounded.self n)).of_le fun i => width_le (good i) i.hkn
  have br : Bounded n r := by
    refine (((Bounded.const 2).mul (Bounded.self n)).pow C).of_le fun i => ?_
    exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos i.hk)).trans (sizes i).2.2.2
  refine ⟨A, C+C, ha, by omega, m, (fun i => tri (r i)), ?_, pm, tri_program pr,
    (fun i => pairRows (P i)), ?_, pairRows_program P ⟨pm,bm⟩ ⟨pr,br⟩ hp⟩
  · intro i
    obtain ⟨admissible, lower, pos, upper⟩ := sizes i
    exact ⟨admissible, paired_bounds i.hkn lower pos upper⟩
  · intro i
    exact ⟨r i, P i, good i, pairRows_base (P i), pairRows_pairs (P i)⟩

end PolylogExtractors.Directions

end

/-! ## Computing the threshold for branch selection -/

section

namespace PolylogExtractors.Vary

/-- Entropy threshold for selecting the logarithmic construction in the joint seed algorithm. -/
@[expose] def first (C : ℕ) (p : Seed) := C * p.price * (p.ρ + scale p.n^2)^2

variable {A C : ℕ}

theorem base_le (p : JointCases A C) : C * p.val.price * (p.val.ρ+1)^2 ≤ p.val.k := by
  obtain ⟨_,_,_,hk,pos,h|h⟩ := p.property
  · have hl : 1 ≤ scale p.val.n := by unfold scale; omega
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_left (one_le_pow₀ hl) _) 2)) h
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos : 0 < p.val.k ^ A)
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk A)) h

theorem lengths (hc : 1 ≤ C) (p : JointCases A C) :
    p.val.a ≤ p.val.n ∧ p.val.d ≤ p.val.n ∧ p.val.R ≤ p.val.n ∧ p.val.ρ ≤ p.val.n := by
  have hl : 1 ≤ Nat.clog 2 (2*(p.val.R+1)) := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) (2*(p.val.R+1))
    by_contra! he
    rw [show Nat.clog 2 (2*(p.val.R+1)) = 0 by omega,pow_zero] at h
    omega
  have ht : 1 ≤ p.val.R+1 := Nat.succ_pos _
  have hprice : C*p.val.price ≤ p.val.n :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos p.val.ρ) (n := 2))).trans
      ((base_le p).trans p.property.2.2.2.1)
  have ha := p.property.2.1
  have cost : scale p.val.n + p.val.a + p.val.d ≤ C*p.val.price :=
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos ht (n := 4))).trans
      (Nat.le_mul_of_pos_right _ hl)).trans (Nat.le_mul_of_pos_left _ hc)
  have h₁ : 1 ≤ C*p.val.price := by omega
  have h₂ : 1 ≤ scale p.val.n+p.val.a+p.val.d := by omega
  have rank : p.val.ρ + 1 ≤ p.val.n :=
    (Nat.le_self_pow (show 2 ≠ 0 by decide) _).trans
      ((Nat.le_mul_of_pos_left _ h₁).trans ((base_le p).trans p.property.2.2.2.1))
  have words : p.val.R+1 ≤ p.val.n := by
    refine le_trans ?_ hprice
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ h₂).trans
        ((Nat.le_mul_of_pos_right _ hl).trans (Nat.le_mul_of_pos_left _ hc)))
  omega

/-- Admissible joint seed parameters paired with an input word of the requested length. -/
abbrev Input (A C : ℕ) := (p : JointCases A C) × Word p.val.n
/-- Bit length of the input on which the seed program runs. -/
abbrev size (x : Input A C) := x.1.val.n
/-- Initial registers containing the seed parameters followed by the encoded input word. -/
abbrev file (x : Input A C) := registers (x.1.val.args ++ [number x.2])

theorem choice (ha : 1 ≤ C) :
    Program (size (A := A) (C := C)) file (fun x => first C x.1.val) := by
  let X := Input A C
  let N := fun x : X => size x
  let F := fun x : X => file x
  have b := Bounded.self N
  have hn : Small N F (fun x => x.1.val.n) := Small.reg 0 (fun _ => rfl) b
  have H (x : X) := lengths ha x.1
  have he : Small N F (fun x => x.1.val.a) :=
    Small.reg 2 (fun _ => rfl) (b.of_le fun x => (H x).1)
  have hd : Small N F (fun x => x.1.val.d) :=
    Small.reg 3 (fun _ => rfl) (b.of_le fun x => (H x).2.1)
  have ht : Small N F (fun x => x.1.val.R) :=
    Small.reg 4 (fun _ => rfl) (b.of_le fun x => (H x).2.2.1)
  have hr : Small N F (fun x => x.1.val.ρ) :=
    Small.reg 5 (fun _ => rfl) (b.of_le fun x => (H x).2.2.2)
  have u := ht.add (.const 1)
  have P := (hn.scale.add he).add hd
  have L := ((Small.const 2).mul u).clog (by decide : 1 < 2)
  have Q := (Small.const C).mul ((P.mul (u.power 4)).mul L)
  exact (Q.mul ((hr.add (hn.scale.power 2)).power 2)).p

end PolylogExtractors.Vary

end

/-! ## The log loss in the one-sided estimate at the chosen row threshold -/

section

namespace PolylogExtractors.Vary

/-- Logarithmic cost factor `⌈log₂(2t)⌉` for `t` blocks, zero at `t = 0`. -/
@[expose] def indexLog (t : ℕ) := Nat.clog 2 (2*t)
/-- List length bound ct(⌊√t⌋+1) also scaling the block length and error exponent. -/
@[expose] def allowance (c t : ℕ) := c*t*(t.sqrt+1)
/-- Divisor 8192D times the list allowance used to set the label entropy threshold. -/
@[expose] def denominator (c t D : ℕ) := 8192*D*allowance c t
/-- Exponent `(32+c)D · indexLog t` bounding the dimension ratio in the correlation estimate. -/
@[expose] def exponent (c t D : ℕ) := (32+c)*D*indexLog t

variable {c t D : ℕ}

theorem allowance_pos (hc : 1 ≤ c) (ht : 1 ≤ t) : 1 ≤ allowance c t :=
  Nat.mul_pos (Nat.mul_pos hc ht) (Nat.succ_pos _)

theorem log_pos (ht : 1 ≤ t) : 1 ≤ indexLog t := by
  have b : 2*t ≤ 2^indexLog t := Nat.le_pow_clog (by decide) _
  by_contra! z
  rw [show indexLog t = 0 by omega,pow_zero] at b
  omega

theorem allowance_sq (c : ℕ) (ht : 1 ≤ t) :
    allowance c t ^ 2 ≤ 4*c^2*t^3 := by
  have root : (t.sqrt+1)^2 ≤ 4*t := by
    rw [add_sq, sq (t.sqrt), one_pow]
    have := Nat.sqrt_le_self t
    have := Nat.sqrt_le t
    omega
  rw [allowance,mul_pow]
  exact (Nat.mul_le_mul_left _ root).trans_eq (by ring)

private theorem exponent_size (c : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ D) :
    16+c + 2*D + 3*indexLog t ≤ exponent c t D := by
  have he := log_pos ht
  have a : c ≤ c*D*indexLog t :=
    (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ he)
  have b : D ≤ D * indexLog t := Nat.le_mul_of_pos_right _ he
  have d : indexLog t ≤ D * indexLog t := Nat.le_mul_of_pos_left _ hd
  rw [exponent,add_mul,add_mul,Nat.mul_assoc 32]
  omega

theorem bound_exp (c : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ D) :
    4*t*D*denominator c t D ≤ 2^exponent c t D := by
  have ht' : t ≤ 2^indexLog t :=
    (show t ≤ 2*t by omega).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  have h := Nat.sqrt_le_self t
  have root : t.sqrt+1 ≤ 2*t := by omega
  calc
    _ ≤ 4*t*D*(8192*D*(c*t*(2*t))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ root))
    _ = 2^16*c*D^2*t^3 := by ring
    _ ≤ 2^16*2^c*(2^D)^2*(2^indexLog t)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := c)).le)
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := D)).le _)) (Nat.pow_le_pow_left ht' _)
    _ = 2^(16+c+2*D+3*indexLog t) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm D 2, Nat.mul_comm (indexLog t) 3,
        pow_add, pow_add, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (exponent_size c ht hd)

end PolylogExtractors.Vary

end

/-! ## Counting lists of frequent labels from one input -/

section

open Classical Finset
namespace PolylogExtractors.Vary

variable {X : Type} [Fintype X] {μ : X → ℝ} {n m J g k : ℕ}

/-- The atom bound can be charged once per distinct predicted label. -/
theorem mass_on {Y : Type} (hμ : ∀ x, 0 ≤ μ x) {f : X → Y} {d : ℝ}
    (cap : ∀ z, marginalLaw μ f z ≤ d) (L : Finset Y) {E : Finset X}
    (he : ∀ x ∈ E, f x ∈ L) : (∑ x ∈ E, μ x) ≤ L.card * d := by
  calc
    _ ≤ ∑ y ∈ L, marginalLaw μ f y := by
      unfold marginalLaw
      rw [sum_comm]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ E) _)
      · refine sum_le_sum fun x hx => ?_
        simp [he x hx]
      · intro x _ _
        exact sum_nonneg fun y _ => by split <;> first | exact le_rfl | exact hμ x
    _ ≤ ∑ _ ∈ L, d := sum_le_sum fun y _ => cap y
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Values exceeding the atom threshold in the original law. -/
@[expose] def frequent (μ : X → ℝ) (k : ℕ) (f : X → Word m) :=
  univ.filter fun y => 1/(2:ℝ)^k < marginalLaw μ f y

theorem frequent_card (hμ : Source μ 0) (k : ℕ) (f : X → Word m) :
    (frequent μ k f).card ≤ 2^k := by
  have b : ((frequent μ k f).card:ℝ)*(1/2^k) ≤ 1 := by
    calc
      _ = ∑ _ ∈ frequent μ k f, 1/(2:ℝ)^k := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ y ∈ frequent μ k f, marginalLaw μ f y :=
        sum_le_sum fun _ e => (mem_filter.mp e).2.le
      _ ≤ ∑ y, marginalLaw μ f y := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => sum_nonneg fun x _ => by split <;> first | exact le_rfl | exact hμ.1 x
      _ = 1 := by
        unfold marginalLaw
        rw [sum_comm, ← hμ.2.1]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_eq_single (f x)]
        · exact ite_eq_left rfl
        · exact fun i _ hi => ite_eq_right (Ne.symm hi)
        · simp
  rw [← mul_div_assoc, mul_one, div_le_one (by positivity)] at b
  exact_mod_cast b

end PolylogExtractors.Vary

end

/-! ## Counting lists of frequent labels from one input -/

section

open Classical Finset
namespace PolylogExtractors.Vary

variable {X : Type} [Fintype X] {μ : X → ℝ} {n m J g k : ℕ}

/-- A prescribed list of J frequent labels can predict at most 2^(J*k)
different values of their sum, even with repeated entries in the list. -/
theorem sum_heavy (hμ : Source μ 0) (k : ℕ) (f : Fin J → X → Word m)
    (b : X → Word m) (hb : ∀ x, b x = ∑ j, f j x)
    (cap : ∀ z, marginalLaw μ b z ≤ 1/(2:ℝ)^g)
    {E : Finset X} (he : ∀ x ∈ E, ∀ j, f j x ∈ frequent μ k (f j)) :
    (∑ x ∈ E, μ x) ≤ (2:ℝ)^(J*k) * (1/2^g) := by
  let R := Fintype.piFinset fun i => frequent μ k (f i)
  let L := R.image fun t => ∑ j, t j
  have small : L.card ≤ 2^(J*k) := by
    refine card_image_le.trans ?_
    rw [Nat.mul_comm J k, pow_mul]
    unfold R
    rw [Fintype.card_piFinset]
    refine (prod_le_prod (fun i _ => frequent_card hμ k (f i))).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin]
  refine (mass_on hμ.1 cap L fun x hx =>
    mem_image.mpr ⟨fun j => f j x, Fintype.mem_piFinset.mpr (he x hx), (hb x).symm⟩).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) (by positivity)

end PolylogExtractors.Vary

end

/-! ## Failure bound for one list of exceptional frequencies -/

section

open Classical Finset
namespace PolylogExtractors.Vary

variable {X : Type} [Fintype X] {μ : X → ℝ} {n m l J g k h : ℕ}
local notation "𝔽" => ZMod 2

/-- Label of a frequency in a fixed row. -/
abbrev Rows (X : Type) (n m : ℕ) := X → Word n →ₗ[𝔽] Word m

/-- A frequency belongs to this set precisely on the rows where its
label is a frequent value. -/
@[expose] def exceptions (μ : X → ℝ) (k : ℕ) (f : Rows X n m) (x : X) :=
  univ.filter fun ξ => f x ξ ∈ frequent μ k (fun z => f z ξ)

theorem zero_mem (hμ : Source μ 0) (hk : 1 ≤ k) (f : Rows X n m) (x : X) :
    0 ∈ exceptions μ k f x := by
  refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  simp only [marginalLaw, map_zero, ↓reduceIte, hμ.2.1]
  exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ one_lt_two (by omega))

/-- Failure on a single list, without a union over distinguished characters.
When a sum is localized, the list itself determines the label to be tested. -/
@[expose] def fails (μ : X → ℝ) (k : ℕ) (f : Rows X n m) (τ : Word l → Word n)
    (ξ : Fin J → Word n) :=
  univ.filter fun x => (∀ i, ξ i ∈ exceptions μ k f x) ∧
    ∃ v, v ≠ 0 ∧ ∑ i, ξ i = τ v

theorem fail_bound (hμ : Source μ 0) (k : ℕ) (f : Rows X n m) (τ : Word l → Word n)
    (cap : ∀ v ≠ 0, ∀ z, marginalLaw μ (fun x => f x (τ v)) z ≤ 1/(2:ℝ)^g)
    (ξ : Fin J → Word n) :
    (∑ x ∈ fails μ k f τ ξ, μ x) ≤ (2:ℝ)^(J*k) * (1/2^g) := by
  by_cases nonempty : (fails μ k f τ ξ).Nonempty
  · obtain ⟨x,hx⟩ := nonempty
    obtain ⟨v,hv,e⟩ := (mem_filter.mp hx).2.2
    refine sum_heavy hμ k (fun j z => f z (ξ j)) _ (fun z => ?_) (cap v hv) ?_
    · rw [← e, map_sum]
    · exact fun z hz i => (mem_filter.mp ((mem_filter.mp hz).2.1 i)).2
  rw [not_nonempty_iff_eq_empty.mp nonempty, sum_empty]
  positivity

end PolylogExtractors.Vary

end
