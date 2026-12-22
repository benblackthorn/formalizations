module

public import PEVaryRowTwo
import PEVaryRowCombine

public section
noncomputable section

/-! # The list branch for either disclosure -/

section

open Classical
namespace PolylogExtractors.Vary.Wide

open Compression Directions

variable {u : Adviser} (w : Wide u) (M : w.Maps) (cover : CoversPairs w.p.k M)
include cover

theorem bound {r : ℕ} {μ ν ω : Word w.p.n → ℝ} {F : Word w.p.n → Word w.p.n → ℝ}
    (p : Source μ w.p.k) (q : Source ν w.p.k) (hr : r ≤ w.p.R)
    (test : ProductTest F w.p.ρ (precision w.p) (w.p.R+1)) (hw : Weight ω)
    (f g : Changes w.p.n r) (T : Word w.p.n → Event r w.p.d) :
    (∑ x, ∑ y, μ x*ν y*actual f g F ω T (w.eval M) x y) ≤ 1/(2:ℝ)^w.p.a := by
  let b := w.L*(r+1)-1
  have hb : b+1 = w.L*(r+1) := Nat.sub_add_cancel (Nat.mul_pos w.rows (Nat.succ_pos _))
  have ht : b+1 ≤ w.t := hb.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hr))
  have top (x y) : actual f g F ω T (w.eval M) x y ≤ 1 := by
    unfold actual
    split
    · apply (le_abs_self _).trans
      rw [abs_mul,abs_mul,test.unit,one_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (bounded _ _)).trans (hw _)
    exact zero_le_one
  have d := w.slope
  have z := w.count
  refine le_trans (two (f := firstOnly _) (g := tuple g) p q rfl rfl
    (by positivity) (by positivity) w.first_cost (w.second_cost hr)
    (w.δ_nonneg b) _ top ?_) (w.final_cost ht)
  intro P Q u' v'
  obtain ⟨e,he,sel⟩ := selected (f := f) cover hb w.job.output_size w.slope w.gapBound u' v'
  exact w.score_piece M f g u'.1 v'.1 test hw hr e he ht sel T

theorem given_right {r : ℕ} {μ ν ω : Word w.p.n → ℝ} {F : Word w.p.n → Word w.p.n → ℝ}
    (p : Source μ w.p.k) (q : Source ν w.p.k) (hr : r ≤ w.p.R)
    (test : ProductTest F w.p.ρ (precision w.p) (w.p.R+1)) (hw : Weight ω)
    (f g : Changes w.p.n r) :
    distance μ ν (fun x y => (if distinct f g x y then F x y else 0)*ω x)
      (fun x y => (y,other (w.eval M) f g x y)) (fun x y => w.eval M (x+y)) ≤
        1/(2:ℝ)^w.p.a := by
  obtain ⟨T,h⟩ := witness (w.eval M) μ ν f g F ω
  exact h.le.trans (w.bound M cover p q hr test hw f g T)

theorem works : w.p.joint (w.eval M) := by
  intro μ ν p q r hr f g F ω test hw
  exact ⟨w.given_right M cover p q hr test hw f g,
    (reversed _ _ _ _ _ _ _).le.trans (w.given_right M cover q p hr test.flip hw g f)⟩

end PolylogExtractors.Vary.Wide

end

/-! ## A uniform loop over all rows -/

section

namespace PolylogExtractors.Vary.Wide

open Tower Rate

variable {X : Type} {a : Adviser} (u : X → Wide a) (z : (x : X) → Word (u x).p.n)
    (M : (x : X) → (u x).Maps)

/-- Input registers holding the wide instance parameters and the encoded word. -/
abbrev file (x : X) := registers ((u x).p.args ++ [number (z x)])

theorem program
    (hi : Small (fun x => (u x).p.n) (file u z) (fun x => Tower.q (u x).i))
    (hL : Small (fun x => (u x).p.n) (file u z) (fun x => (u x).L))
    (hm : Program (fun y : Steps (fun x => (u x).L) => (u y.1).p.n)
      (Program.indexed (file u z) (fun x => (u x).L))
      (fun y => number (M y.1 y.2 (z y.1)))) :
    Program (fun x => (u x).p.n) (file u z)
      (fun x => number ((u x).eval (M x) (z x))) := by
  let N := fun x => (u x).p.n
  let F := file u z
  let L := fun x => (u x).L
  have b := Bounded.self N
  have room (x : X) : (u x).job.P ≤ N x := (u x).job.fits
  have hn : Small N F (fun x => (u x).p.n) := Small.reg 0 (fun _ => rfl) b
  have ha : Small N F (fun x => (u x).p.a) :=
    Small.reg 2 (fun _ => rfl) (b.of_le fun x => (u x).job.params.2.1.trans (room x))
  have hd : Small N F (fun x => (u x).p.d) :=
    Small.reg 3 (fun _ => rfl) (b.of_le fun x => (u x).job.params.2.2.trans (room x))
  have hR : Small N F (fun x => (u x).p.R) :=
    Small.reg 4 (fun _ => rfl) (b.of_le fun x => (Nat.le_succ _).trans
      ((Nat.le_mul_of_pos_left _ (u x).rows).trans (u x).job.limit))
  have hz : Program N F (fun x => number (z x)) := Program.reg 6 (fun _ => rfl) (b.word z)
  have hp : Small N F (fun x => (u x).job.P) := (hn.scale.add ha).add hd
  have hs : Small N F (fun x => Tower.q (u x).job.index) :=
    ((Small.const (2^19)).mul hp).qLevel
  have hj : Small N F (fun x => Tower.q (u x).job.j) := ((Small.const 10).mul hs.degree).qLevel
  have hT : Small N F (fun x => (u x).t) := hL.mul (hR.add (.const 1))
  let request := fun y : Steps L => (u y.1).job.request
  have length := a.small request (hn.ix L) (hT.ix L) (hj.degree.ix L) (hd.ix L)
  have hc := hL.clog (by decide : 1 < 2)
  have hv := Program.wordAt (hc.ix L) hL.index.p
  have ht := Program.concat (hz.ix L) hv (hn.ix L)
  have hw := Compression.program (j := fun y : Steps L => (u y.1).i)
    (x := fun y => M y.1 y.2 (z y.1)) (hi.ix L) length hm
  have hname := Compression.name_program (j := fun y : Steps L => (u y.1).job.j)
    (x := fun y => tag y.2 (z y.1)) (hj.ix L) ((hn.add hc).ix L) ht hw
  exact Program.sumWords (u := fun x v => (u x).answer (M x) v (z x)) hd hL
    (a.program request (hn.ix L) (hT.ix L) (hj.degree.ix L) (hd.ix L) hw hname)

end PolylogExtractors.Vary.Wide

end

/-! ## Calling the list and projection programs from the seed registers -/

section

namespace PolylogExtractors.Rate

open Directions

variable {A : ℕ} {X : Type} {m L : DirectionCase A → ℕ}

/-- The row counter is the only extra register needed to call the list. -/
theorem calls
    (pm : Program (fun i : DirectionCase A => i.n) listArgs m)
    (pL : Program (fun i : DirectionCase A => i.n) listArgs L)
    (M : (i : DirectionCase A) → Fin (L i) → Lin i.n (m i))
    (cov : ∀ i, CoversPairs i.k (M i)) (pM : Computed M)
    (D : X → DirectionCase A) (z : (x : X) → Word (D x).n) (F : X → ℕ → ℕ)
    (p₀ : ∀ x, F x 0 = (D x).n) (p₁ : ∀ x, F x 1 = (D x).k)
    (p₆ : ∀ x, F x 6 = number (z x)) (limit : ∀ x, L (D x) ≤ (D x).n) :
    Small (fun x => (D x).n) F (fun x => m (D x)) ∧
    Small (fun x => (D x).n) F (fun x => L (D x)) ∧
    Program (fun y : Steps (fun x => L (D x)) => (D y.1).n)
      (Program.indexed F (fun x => L (D x)))
      (fun y => number (M (D y.1) y.2 (z y.1))) := by
  let n := fun x => (D x).n
  let rows := fun x => L (D x)
  have b := Bounded.self n
  have hn : Program n F (fun x => (D x).n) := Program.reg 0 p₀ b.fits
  have hk : Program n F (fun x => (D x).k) :=
    Program.reg 1 p₁ (b.of_le fun x => (D x).hkn).fits
  have hz : Program n F (fun x => number (z x)) := Program.reg 6 p₆ (b.word z)
  have read {a : DirectionCase A → ℕ}
      (p : Program (fun i : DirectionCase A => i.n) listArgs a) :
      Program n F (fun x => a (D x)) := by
    refine p.runComputed D b 2 ?_ ?_
    · intro j
      match j with
      | 0 => exact hn
      | 1 => exact hk
      | j+2 => exact .const 0
    · intro x j hj
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' hj
      rfl
  have hL : Small n F rows := ⟨read pL,b.of_le limit⟩
  have bm : Bounded n (fun x => m (D x)) := by
    refine ((Bounded.const 2).mul b).of_le ?_
    intro x
    obtain ⟨_,_,h,_,_⟩ := cov (D x)
    exact width_le h (D x).hkn
  refine ⟨⟨read pm,bm⟩,hL,?_⟩
  refine Program.runComputed pM (fun y : Steps rows => ⟨D y.1,y.2,z y.1⟩)
    (b.pull Sigma.fst) 4 ?_ ?_
  · intro j
    match j with
    | 0 => exact hn.ix rows
    | 1 => exact hk.ix rows
    | 2 => exact hL.index.p
    | 3 => exact hz.ix rows
    | j+4 => exact .const 0
  · intro y j hj
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' hj
    rfl

end PolylogExtractors.Rate

end

/-! ## A fixed exponent covers the whole direction list -/

section

namespace PolylogExtractors.Vary

open Rate (reduce_exponent)

theorem rate_budget (A B c u : ℕ) (ha : 1 ≤ A) (hc : 1 ≤ c) (hu : 1 ≤ u) :
    ∃ A₀ C : ℕ, 1 ≤ A₀ ∧ 1 ≤ C ∧ ∀ {n k ρ T P : ℕ},
      1 ≤ k → k ≤ n → 1 ≤ T → 1 ≤ P →
      C * (P * T^4 * indexLog T) * (ρ+1)^2 * n^A₀ ≤ k * k^A₀ →
      (2*n)^A ≤ n*k^A ∧ ∀ {m L : ℕ}, n*k^B ≤ m*(2*n)^B → 1 ≤ L → L*k^B ≤ (2*n)^B →
      budget c u P (L*T) (inflate B n k) (4096*(ρ+1)) ≤ min k m := by
  let d := B*8
  let e := A+(d+B)
  let W := 2^8*overhead c u*4096^2
  have hw : 1 ≤ W :=
    Nat.mul_pos (Nat.mul_pos (by decide) (overhead_pos hc hu)) (by decide)
  refine ⟨e,W*2^e,by omega,Nat.mul_pos hw (Nat.pow_pos (by decide)),?_⟩
  intro n k ρ T P hk hkn ht hp h
  let g := W * P * T^4 * indexLog T * (ρ+1)^2
  have hg : 1 ≤ g := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hw hp)
    (Nat.pow_pos ht)) (log_pos ht)) (Nat.pow_pos (by omega))
  have bound : g * (2*n)^e ≤ k * k^e := by
    rw [mul_pow]
    unfold g
    exact le_trans (le_of_eq (by ring)) h
  constructor
  · exact (Nat.le_mul_of_pos_left _ hg).trans
      ((reduce_exponent hk hkn (Nat.le_add_right A _) bound).trans (Nat.mul_le_mul_right _ hkn))
  intro m L hm hl hb
  let x := budget c u P (L*T) (inflate B n k) (4096*(ρ+1))
  have cost : x * k^d ≤ g * (2*n)^d := by
    have b := Nat.mul_le_mul_left (overhead c u * P * (4096*(ρ+1))^2)
      (inflate_cost B hk hkn ht hl hb)
    unfold x g W d budget
    exact le_trans (le_of_eq (by ring)) (b.trans_eq (by ring))
  refine le_min (Nat.le_of_mul_le_mul_right
    (cost.trans (reduce_exponent hk hkn (by unfold e; omega) bound)) (Nat.pow_pos hk)) ?_
  have aux : g * (2*n)^(d+B) ≤ k * k^(d+B) :=
    reduce_exponent hk hkn (Nat.le_add_left _ _) bound
  rw [pow_add _ d B,pow_add k d B,← mul_assoc] at aux
  have final : x * (2*n)^B ≤ k * k^B := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hk : 0 < k^d)
    rw [mul_right_comm x, mul_assoc k, mul_comm (k^B)]
    exact (Nat.mul_le_mul_right _ cost).trans aux
  exact Nat.le_of_mul_le_mul_right
    (final.trans ((Nat.mul_le_mul_right _ hkn).trans hm)) (Nat.pow_pos (by omega))

end PolylogExtractors.Vary

end

/-! ## The uniform rate alternative of the seed theorem -/

section

namespace PolylogExtractors.Vary

open Directions Tower

/-- The field index need not be a register. The parameter 3^i is a
    quarter of the supplied list width. -/
private theorem parameter {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {i : X → ℕ}
    (hm : Small n v (fun x => deg (i x) + deg (i x))) :
    Small n v (fun x => q (i x)) :=
  (hm.div (.const 4)).agree fun x => by unfold deg; omega

/-- The second inequality in the domain pays for every row, including all
    pairwise sums. The program receives the same registers in both branches. -/
theorem withRows (a : Adviser) (pairs : PairDirections) :
    ∃ A₀ C : ℕ, 1 ≤ A₀ ∧ 1 ≤ C ∧ WithRows A₀ C := by
  obtain ⟨A,B,hA,hB,m,L,sizes,pm,pL,M,cov,pM⟩ := pairs
  choose j hj using fun i => (sizes i).1
  have width : m = fun i => deg (j i) + deg (j i) := by
    funext i
    rw [hj i,deg,q]
    omega
  subst m
  obtain ⟨A₀,C,ha,hc,paid⟩ := rate_budget A B a.c (2^10*2^19) hA a.pos (by decide)
  let I := RateCases A₀ C
  have afford (y : I) :=
    paid (n := y.val.n) (k := y.val.k) (T := y.val.R+1)
      (P := scale y.val.n+y.val.a+y.val.d) (ρ := y.val.ρ)
      y.property.2.2.2.2.1 y.property.2.2.2.1 (Nat.succ_pos _)
      (y.property.2.2.1.trans (Nat.le_add_left _ _)) y.property.2.2.2.2.2
  let D : I → DirectionCase A := fun y =>
    ⟨y.val.n,y.val.k,y.property.2.2.2.2.1,y.property.2.2.2.1,(afford y).1⟩
  let u : I → Wide a := fun y =>
    ⟨y.val,y.property.1,y.property.2.2.1,y.property.2.2.2.1,
      y.property.2.2.2.2.1,j (D y),L (D y),(sizes (D y)).2.2.1,
      inflate B y.val.n y.val.k,inflate_pos _ _ _,
      inflate_fits y.property.2.2.2.2.1 (sizes (D y)).2.1,
      ratio_le hB y.property.2.2.2.2.1 y.property.2.2.2.1,
      (afford y).2 (sizes (D y)).2.1 (sizes (D y)).2.2.1 (sizes (D y)).2.2.2⟩
  refine ⟨A₀,C,ha,hc,(fun y => (u y).eval (M (D y))),
    (fun y => (u y).works _ (cov (D y))),?_⟩
  let X := (y : I) × Word y.val.n
  let F := Wide.file (fun x : X => u x.1) (fun x => x.2)
  obtain ⟨hm,hL,hM⟩ := Rate.calls pm pL M cov pM
    (fun x : X => D x.1) (fun x => x.2) F (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => (u x.1).rows_le)
  exact Wide.program (fun x : X => u x.1) (fun x => x.2) (fun x => M (D x.1))
    (parameter (i := fun x : X => j (D x.1)) hm) hL hM

end PolylogExtractors.Vary

end

/-! ## The short seed with a single joint profile per prescribed tuple -/

section

namespace PolylogExtractors.Vary

theorem jointSeed_of (advice : WeightedAdvice) (sel : JointProjectionSelector)
    (pairs : Directions.PairDirections) : ∃ A₀, 1 ≤ A₀ ∧ JointSeed A₀ := by
  obtain ⟨a⟩ := adviser advice
  obtain ⟨s⟩ := picker sel
  obtain ⟨A₀,D,hA,_,hD⟩ := withRows a pairs
  exact ⟨A₀,hA,combine a s hD⟩

end PolylogExtractors.Vary

end

/-! ## The rounded block size as a register computation -/

section

namespace PolylogExtractors.Comparison
open Finset

/-- Ceiling of √T for positive T, with block size one at zero. -/
@[expose] def blockSize (T : ℕ) := (T-1).sqrt+1

theorem below {T : ℕ} (hT : 1 ≤ T) : blockSize T ≤ T := by
  unfold blockSize
  have := Nat.sqrt_le_self (T-1)
  omega

theorem square (T : ℕ) : T ≤ blockSize T * blockSize T :=
  (show T ≤ T-1+1 by omega).trans (Nat.succ_le_succ_sqrt (T-1))

private theorem count {T : ℕ} (ht : 1 ≤ T) :
    (∑ i ∈ range T, min 1 (T-i*i)) = blockSize T := by
  have he (i : ℕ) : min 1 (T-i*i) = if i < blockSize T then 1 else 0 := by
    have hm : i < blockSize T ↔ i*i < T := by
      rw [blockSize, Nat.lt_succ_iff, Nat.le_sqrt]
      omega
    split <;> omega
  have hs : (range T).filter (fun i => i < blockSize T) = range (blockSize T) := by
    ext i
    simp only [mem_filter,mem_range]
    have := below ht
    omega
  simp_rw [he]
  rw [← sum_filter,hs]
  simp

theorem root_small {X : Type} {N f : X → ℕ} {F : X → ℕ → ℕ}
    (h : Small N F f) (ht : ∀ x, 1 ≤ f x) : Small N F (fun x => blockSize (f x)) := by
  refine ⟨?_,h.b.of_le fun x => below (ht x)⟩
  have hq := (Small.const 1).minVal ((h.ix f).sub (h.index.mul h.index))
  exact (Program.rangeSum (q := fun x i => min 1 (f x-i*i)) h hq.p).agree fun x => count (ht x)

end PolylogExtractors.Comparison

end

/-! ## Parameters of the weighted comparison -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance

variable (a : AdviceRequest)

/-- Limit on the number of rivals added per round. -/
@[expose] def b := blockSize a.T
/-- Error exponent per round, 2000 times half the advice length. -/
@[expose] def H := 2000*a.p
/-- Internal key length padded to 2^160 times the error exponent. -/
@[expose] def D := 2^160*H a
/-- Prefix length reserved for the cubic initializer. -/
@[expose] def v := 2^24*D a
/-- Long answer length allowing room for a block of rival keys. -/
@[expose] def w := (128+16*b a)*D a
/-- Input bits per marked word, proportional to T times block size times key length. -/
@[expose] def len := 2^32*a.T*b a*D a
/-- Exclusion exponent covering transcript counts and all disclosed answers. -/
@[expose] def bits := 100*a.T*(v a+4*b a*D a+4*w a+4*a.p)
/-- Long answer length in units of the error exponent `H`. -/
@[expose] def w₀ := (128+16*b a)*2^160
/-- Input length per word in units of the error exponent `H`. -/
@[expose] def len₀ := 2^32*a.T*b a*2^160
/-- Common avoidance radius for both reads, proportional to w/H. -/
@[expose] def radius (c : ℕ) := c*w₀ a
/-- Number of summands from the exceptional set in the gap test, counting repetitions and zero
padding. -/
@[expose] def entries (c : ℕ) := 4*(c*len₀ a)

theorem factor_w : w a = w₀ a*H a := by rw [w,w₀,D,mul_assoc]
theorem factor_l : len a = len₀ a*H a := by simp only [len,len₀,D,mul_assoc]

theorem pos : 1 ≤ a.p := a.hd.trans a.hdp
theorem large : 1 ≤ H a := Nat.mul_pos (by decide) (pos a)
theorem big : 1 ≤ D a := Nat.mul_pos (by decide) (large a)
theorem size_b : 1 ≤ b a := Nat.succ_pos _
theorem size_v : a.p ≤ v a := by
  unfold v D H
  omega
theorem size_d : a.p ≤ D a := by
  unfold D H
  omega
theorem power : 2^14*a.p+4*a.p+H a ≤ D a := by
  unfold D H
  omega
theorem size_pair : v a+v a ≤ 2^200*a.p := by
  unfold v D H
  omega

end Balance

end PolylogExtractors.Comparison

end
