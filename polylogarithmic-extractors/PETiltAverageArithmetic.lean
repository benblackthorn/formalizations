module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import PERankProgram
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Abs

public section
noncomputable section

/-! # Two full-rank tests and the corrected output bits -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Port

open JointCells
variable {I : Type} {r : I → ℕ} {o : I → ℕ → ℕ} {p : I → Plan}
  {A : ℕ} {kit : Kit A}
open Disclosure

/-- Extend each list case by fixing the mode and seed multiplier. -/
abbrev decorate (z : I → ListCase) (b : Mode) (c : ℕ) : I → Plan :=
  fun i => ⟨z i,b,c⟩

variable {z : I → ListCase} {b : Mode} {c : ℕ}

theorem corrected (h : Port r o (decorate z b c))
    (f : ∀ i, Fits kit (decorate z b c i)) (a : Bool)
    {s : ∀ i, Word (decorate z b c i).d} {x : ∀ i, Word (Disclosure.ambient b (z i).n)}
    (u : Program r o (fun i => number (s i))) (j : Program r o (fun i => number (x i))) :
    Program r o (fun i => number (((f i).make a).H (s i) (x i))) := by
  let n := fun i => (z i).n
  let m := fun i => (z i).m+a.toNat-(decorate z b c i).d
  let H := fun i => (f i).prefixHash a (s i)
  have N : Small r o n := h.dim
  have M : Small r o m := h.tail a
  have pos : ∀ i, 0 < n i := fun i => (f i).1.dim
  have lin (i) (x y : Word (Disclosure.ambient b (z i).n)) : H i (x+y) = H i x + H i y :=
    ((f i).prefix_strong a).1 _ x y
  have l : Program r o (fun i => number (H i (x i))) := h.first_read f a (z := s) (x := x) u j
  have w := Program.oneHot (N.ix n) (a := fun i => i.2) N.index
  have g := Echelon.program_rank (L := fun i => H i ∘ first b (n i)) N M pos
    (fun i x y => by simp only [Function.comp_apply,first_add,n,lin i])
    ((h.ix n).first_read (fun i => f i.1) a (z := fun i => s i.1)
      (x := fun i => first b (n i.1) (Pi.single i.2 1)) (u.ix n) (first_prog (N.ix n) b w))
  have e := Echelon.program_rank (L := fun i => H i ∘ last b (n i)) N M pos
    (fun i x y => by simp only [Function.comp_apply,last_add,n,lin i])
    ((h.ix n).first_read (fun i => f i.1) a (z := fun i => s i.1)
      (x := fun i => last b (n i.1) (Pi.single i.2 1)) (u.ix n) (last_prog (N.ix n) b w))
  refine ((g.mul e).branch (fallback_prog N M b j) l).agree fun i => ?_
  change (if Program.truth (Function.Surjective (H i ∘ first b (n i))) *
    Program.truth (Function.Surjective (H i ∘ last b (n i))) = 0 then _ else _) =
    number ((if Repair.fills (first b (n i)) (last b (n i)) (H i) then H i
      else fallback b (n i) (m i)) (x i))
  by_cases y : Function.Surjective (H i ∘ first b (n i)) <;>
    by_cases t : Function.Surjective (H i ∘ last b (n i)) <;>
    simp [Program.truth,Repair.fills,y,t]

end PolylogExtractors.JointChanges.Port

end

/-! ## Parsing the actual seed, including the rare low-bit reset -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Port

open JointCells
variable {I : Type} {r : I → ℕ} {o : I → ℕ → ℕ} {p : I → Plan}
  {A : ℕ} {kit : Kit A}

theorem keep (h : Port r o p) : Program r o (fun i => (p i).keep) :=
  let d := h.names.shift
  let e := (h.names.sub h.error).shift
  d.sub (e.sub (((d.sub e).div h.changes.p).add (.const 1)))

theorem remainder (h : Port r o p) :
    Program r o (fun i => (p i).effective+2-((p i).t+1)*(p i).m-2*(p i).b) :=
  ((((h.entropy.sub h.obs).add (.const 2)).sub
    ((h.changes.add (.const 1)).mul h.width)).sub ((Small.const 2).mul h.error)).p

theorem parse (h : Port r o p) (f : ∀ i, (p i).Setup) (a : Bool)
    {z : ∀ i, Word (p i).e} (w : Program r o (fun i => number (z i))) :
    Program r o (fun i => number ((p i).parse a (z i))) := by
  by_cases e : a = true
  · exact ((w.mod h.keep).mod h.names.shift).agree fun i => by
      simp only [Plan.parse,ite_eq_left e,ListCase.unpack_value]
  let s := fun i => ListCase.unpack (p i).d (number (z i))
  have u : Program r o (fun i => number (s i)) :=
    (w.mod h.names.shift).agree fun _ => (ListCase.unpack_value _ _).symm
  have v : Program r o (fun i => number (Plan.reset (s i))) :=
    (u.sub (u.mod (.const 2))).agree fun _ => (Plan.reset_value _).symm
  have b := (w.div h.names.shift).mod ((Small.const 10).mul h.cost).shift
  refine ((h.remainder.add b).branch v u).agree fun i => ?_
  have c := (f i).ent.1
  have t : ((p i).effective+2-((p i).t+1)*(p i).m-2*(p i).b = 0) ↔
      (p i).exactLength := by unfold Plan.exactLength; omega
  simp only [Plan.parse,ite_eq_right e,Nat.add_eq_zero_iff,t]
  split <;> rfl

end PolylogExtractors.JointChanges.Port

end

/-! ## Evaluating the seed, corrected hash and packed output -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Port

open JointCells
variable {I : Type} {r : I → ℕ} {o : I → ℕ → ℕ} {p : I → Plan}
  {A : ℕ} {kit : Kit A}

theorem output {z : I → ListCase} {b : Mode} {c : ℕ}
    (h : Port r o (decorate z b c)) (f : ∀ i, Fits kit (decorate z b c i)) (a : Bool)
    {x : ∀ i, Word (Disclosure.ambient b (z i).n)}
    (j : Program r o (fun i => number (x i))) :
    Program r o (fun i => number (((f i).make a).eval (x i))) := by
  let u := fun i => ((f i).make a).G (x i)
  let s := fun i => (decorate z b c i).parse a (u i)
  have k := h.seed f a (x := x) j
  have t := h.parse (fun i => (f i).1) a (z := u) k
  have y := h.corrected f a (s := s) (x := x) t j
  refine (t.add (h.names.shift.mul y)).agree fun i => ?_
  have w : (decorate z b c i).d ≤ (z i).m+a.toNat := by
    have g := (f i).1.sizes
    change (decorate z b c i).d ≤ (decorate z b c i).m+a.toNat
    omega
  exact (Plan.packed w (s i) (((f i).make a).H (s i) (x i))).symm

theorem pair {z : I → ListCase} {b : Mode} {c : ℕ}
    (h : Port r o (decorate z b c)) (f : ∀ i, Fits kit (decorate z b c i)) (a : Bool)
    {x y : ∀ i, Word (z i).n}
    (j : Program r o (fun i => number (x i))) (k : Program r o (fun i => number (y i))) :
    Program r o (fun i => number ((f i).produce a (x i,y i))) := by
  have l := Disclosure.first_prog h.dim b (x := x) j
  have t := Disclosure.last_prog h.dim b (x := y) k
  exact h.output f a (x := fun i =>
    Disclosure.first b (z i).n (x i) + Disclosure.last b (z i).n (y i))
    (Program.binarySum h.ambient l t)

end PolylogExtractors.JointChanges.Port

end

/-! ## Bounding the original six registers -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Fits

open Plan JointCells
variable {A : ℕ} {kit : Kit A} {p : Plan} {a : Bool}

theorem rank (h : Fits kit p) : p.ρ ≤ p.n := by
  have l : p.m/4 ≤ p.n := by have := h.dim; have := h.1.valid_m; omega
  have t : 1 ≤ Nat.clog 2 (2*(p.need.R+1)) := by
    by_contra! hn
    have z := Nat.le_pow_clog (by decide : 1 < 2) (2*(p.need.R+1))
    rw [show Nat.clog 2 (2*(p.need.R+1)) = 0 by omega, pow_zero] at z
    omega
  have d : 1 ≤ kit.J*p.need.price := by
    have g : 0 < scale p.need.n := by unfold scale; omega
    exact Nat.mul_pos kit.hj (Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) t)
  refine le_trans ?_ l
  rcases h.2.1 with ⟨hk,r|r⟩
  · exact (Nat.le_add_right p.ρ (scale p.n^2)).trans ((Nat.le_self_pow
      (by decide : 2 ≠ 0) _).trans ((Nat.le_mul_of_pos_left _ d).trans r))
  have f := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left (kit.J*p.need.price*(p.ρ+1)^2) (Nat.pow_le_pow_left l A)).trans r)
    (Nat.pow_pos hk)
  exact (Nat.le_succ p.ρ).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ d).trans f))

theorem bounds (h : Fits kit p) : p.k ≤ p.v.n ∧ p.b ≤ p.n ∧ p.t ≤ p.n ∧
    p.obs ≤ p.n ∧ p.ρ ≤ p.n := by
  have := h.dim
  have := h.1.cap
  have := h.1.valid_m
  have := h.1.obs_le
  have := h.1.obs_bound
  have := h.1.many
  have := h.rank
  omega

end PolylogExtractors.JointChanges.Fits

end

/-! ## The program with the six public numbers and two input words -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Port

open JointCells
variable {I : Type} {r : I → ℕ} {o : I → ℕ → ℕ} {p : I → Plan}
  {A : ℕ} {kit : Kit A}

variable {z : I → ListCase} {b : Mode} {c : ℕ}

/-- Bit length of each input word in the indexed call. -/
abbrev size (z : I → ListCase) (x : Calls (fun i => (z i).n)) := (z x.1).n

/-- Initial registers holding the case parameters and integer encodings of both inputs. -/
abbrev inputs (z : I → ListCase) (x : Calls (fun i => (z i).n)) :=
  registers ((z x.1).args ++ [number x.2.1,number x.2.2])

theorem parameters (h : ∀ i, Fits kit (decorate z b c i)) :
    Port (size z) (inputs z) (decorate (fun x => z x.1) b c) := by
  let u := Bounded.self (size z)
  have n : Small (size z) (inputs z) (size z) := .reg 0 (fun _ => rfl) u
  have d := Disclosure.ambient_cost n b
  exact ⟨n,d,.reg 1 (fun _ => rfl) (u.of_le fun x => (h x.1).bounds.1),
    .reg 2 (fun _ => rfl) (d.b.of_le fun x => (h x.1).bounds.2.1),
    .reg 3 (fun _ => rfl) (d.b.of_le fun x => (h x.1).bounds.2.2.1),
    .reg 4 (fun _ => rfl) (d.b.of_le fun x => (h x.1).bounds.2.2.2.1),
    .reg 5 (fun _ => rfl) (d.b.of_le fun x => (h x.1).bounds.2.2.2.2),.const c⟩

theorem program (h : ∀ i, Fits kit (decorate z b c i)) (a : Bool) :
    Program (size z) (inputs z) (fun x => number ((h x.1).produce a x.2)) := by
  let u := Bounded.self (size z)
  have j : Program (size z) (inputs z) (fun x => number x.2.1) :=
    Program.reg 6 (fun _ => rfl) (u.word fun x => x.2.1)
  have k : Program (size z) (inputs z) (fun x => number x.2.2) :=
    Program.reg 7 (fun _ => rfl) (u.word fun x => x.2.2)
  exact (parameters h).pair (kit := kit) (fun x => h x.1) a
    (x := fun x => x.2.1) (y := fun x => x.2.2) j k

end PolylogExtractors.JointChanges.Port

end

/-! ## Uniform constructions at both lengths under the stated entropy price -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges

open JointCells

/-- The schemes and their programs have no source, observation or adversary arguments. -/
theorem construction {A : ℕ} (seed : JointSeed A) (bit : LastBit)
    (fit : ∀ kit : Kit A, ∃ C C₁ : ℕ, 1 ≤ C ∧ 1 ≤ C₁ ∧
      ∀ (v : ListCase) (mode : Mode), Valid A C v → Fits kit ⟨v,mode,C₁⟩) :
    Construction A := by
  obtain ⟨kit⟩ := kit_of seed staggered_reads
  obtain ⟨C,C₁,hc,hc₁,w⟩ := fit kit
  refine ⟨C,C₁,hc,hc₁,?_⟩
  intro mode
  have base (i : Domain A C) : Fits kit ⟨i.val,mode,C₁⟩ := w _ _ i.property
  have extra (i : {v : ListCase // Valid A C v ∧ v.second}) :
      Fits kit ⟨i.val,mode,C₁⟩ := w _ _ i.property.1
  constructor
  · refine ⟨fun i => (base i).produce false,fun i => ?_,?_⟩
    · exact ⟨(base i).protected_outputs bit (by simp),(base i).onto,
        (base i).alphabet (by simp)⟩
    exact Port.program (z := fun i : Domain A C => i.val)
      (b := mode) (c := C₁) (kit := kit) base false
  refine ⟨fun i => (extra i).produce true,fun i => ?_,?_⟩
  · exact ⟨(extra i).protected_outputs bit (fun _ => i.property.2),
      (extra i).alphabet (fun _ => i.property.2)⟩
  exact Port.program (z := fun i : {v : ListCase // Valid A C v ∧ v.second} => i.val)
    (b := mode) (c := C₁) (kit := kit) extra true

end PolylogExtractors.JointChanges

end

/-! ## The two rounded roots in the signed second moment -/

section

namespace PolylogExtractors.Tilt

/-- The integer root at a target value. -/
def root (x : ℝ) : ℤ := ⌊x + 1/4⌋

/-- Signed error of the root. -/
def offset (x : ℝ) : ℝ := x - root x

/-- The quadratic with roots near the two extremal counts. -/
def poly (a σ z : ℝ) : ℝ := (z - root (a + σ)) * (z - root (a - σ))

theorem offset_bounds (x : ℝ) : -(1/4) ≤ offset x ∧ offset x < 3/4 := by
  unfold offset root
  constructor
  · linarith only [Int.floor_le (x + 1/4)]
  · linarith only [Int.lt_floor_add_one (x + 1/4)]

theorem coeff_bounds (a σ : ℝ) :
    1/2 ≤ 1 + offset (a + σ) + offset (a - σ) ∧
    |offset (a + σ) + offset (a - σ)| ≤ 3/2 := by
  obtain ⟨l₁, u₁⟩ := offset_bounds (a + σ)
  obtain ⟨l₂, u₂⟩ := offset_bounds (a - σ)
  rw [abs_le]
  exact ⟨by linarith only [l₁, l₂], by linarith only [l₁, l₂], by linarith only [u₁, u₂]⟩

theorem poly_expand (a σ z : ℝ) :
    poly a σ z = (z - a)^2 + (offset (a + σ) + offset (a - σ)) * (z - a) +
      (offset (a + σ) - σ) * (offset (a - σ) + σ) := by
  unfold poly offset
  ring

private theorem root_le (z x : ℝ) : |z - root x| ≤ |z - x| + 3/4 := by
  obtain ⟨hl, hu⟩ := offset_bounds x
  unfold offset at hl hu
  have h : |x - root x| ≤ 3/4 := abs_le.mpr ⟨by linarith only [hl], hu.le⟩
  exact (abs_sub_le z x (root x : ℝ)).trans (add_le_add le_rfl h)

/-- Take `x` to be the nearer target. Close to both `x` and an integer,
that integer must be the rounded root. -/
private theorem near_target (x y σ z : ℝ) (i : ℤ) (hσ : 0 ≤ σ) (hxy : |x-y| ≤ 2*σ) :
    |z - root x| * |z - root y| ≤ 64 * (1 + 2*σ) * ((z-x)^2 + |z-i|) := by
  have hx := root_le z x
  have hy : |z - root y| ≤ |z-x| + 2*σ + 3/4 := by
    linarith only [root_le z y, abs_sub_le z x y, hxy]
  have hscale : 0 ≤ 64 * (1 + 2*σ) := by linarith only [hσ]
  rcases le_or_gt (1/8 : ℝ) |z-x| with hr | hr
  · have h₁ : |z - root x| ≤ 8 * |z-x| := by linarith only [hx, hr]
    have h₂ : |z - root y| ≤ 8 * (1 + 2*σ) * |z-x| := by
      linarith only [hy, hr, mul_le_mul_of_nonneg_left hr hσ]
    calc
      _ ≤ 8 * |z-x| * (8 * (1 + 2*σ) * |z-x|) :=
        mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
      _ = 64 * (1 + 2*σ) * |z-x|^2 := by ring
      _ ≤ _ := by
        rw [sq_abs]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hscale
  · have h₁ : |z - root x| ≤ 64 * |z-i| := by
      rcases le_or_gt (1/8 : ℝ) |z-i| with hi | hi
      · linarith only [hx, hr, hi]
      obtain ⟨hr₁, hr₂⟩ := abs_lt.mp hr
      obtain ⟨hi₁, hi₂⟩ := abs_lt.mp hi
      have he : root x = i := by
        unfold root
        apply Int.floor_eq_iff.mpr
        constructor <;> linarith only [hr₁, hr₂, hi₁, hi₂]
      rw [he]
      linarith only [abs_nonneg (z-i)]
    have h₂ : |z - root y| ≤ 1 + 2*σ := by linarith only [hy, hr]
    calc
      _ ≤ 64 * |z-i| * (1 + 2*σ) :=
        mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
      _ = 64 * (1 + 2*σ) * |z-i| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hscale

/-- Any integer witness may be used to pay for the rounding error. -/
theorem abs_poly_le (a σ z : ℝ) (i : ℤ) (hσ : 0 ≤ σ) :
    |poly a σ z| ≤ 64 * (1 + 2*σ) * ((|z-a| - σ)^2 + |z-i|) := by
  rw [poly, abs_mul]
  rcases le_total a z with ha | ha
  · rw [abs_of_nonneg (sub_nonneg.mpr ha), show z-a-σ = z-(a+σ) by ring]
    exact near_target (a+σ) (a-σ) σ z i hσ (abs_le.mpr
      ⟨by linarith only [hσ], by linarith only [hσ]⟩)
  · rw [abs_of_nonpos (sub_nonpos.mpr ha), show -(z-a)-σ = -(z-(a-σ)) by ring,
      neg_sq, mul_comm |z - root (a+σ)|]
    exact near_target (a-σ) (a+σ) σ z i hσ (abs_le.mpr
      ⟨by linarith only [hσ], by linarith only [hσ]⟩)

end PolylogExtractors.Tilt

end

/-! ## Coefficients of the tilted quadratic test -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

/-- Coefficient of `z−a` in the quadratic with roots `⌊a±σ+1/4⌋`. -/
@[expose] def linear (a σ : ℝ) := offset (a+σ) + offset (a-σ)
/-- Value at `a` of the quadratic with roots `⌊a±σ+1/4⌋`. -/
@[expose] def free (a σ : ℝ) := (offset (a+σ)-σ)*(offset (a-σ)+σ)

/-- Weight on v in the square bound, raised to 4/3 when v<½. -/
@[expose] def low (v : ℝ) : ℝ := if v < 1/2 then 4/3 else 1
/-- Weight on r² in the square bound, lowered to ¾ when v<½. -/
@[expose] def high (v : ℝ) : ℝ := if v < 1/2 then 3/4 else 1
/-- Activate the perturbation ξ only for relative masses between ½ and 2 inclusive. -/
@[expose] def tilt (ξ v : ℝ) : ℝ := if 1/2 ≤ v ∧ v ≤ 2 then ξ else 0

/-- Sign-dependent coefficient of the centered second moment in the quadratic estimate. -/
@[expose] def test (ξ v b : ℝ) := high v - tilt ξ v*b
/-- Linear coefficient of the rounded quadratic scaled by the active tilt divided by a. -/
@[expose] def correction (ξ v a σ : ℝ) := tilt ξ v * linear a σ / a
/-- Coefficient of √a·U after correcting for the linear term of the rounded quadratic. -/
@[expose] def slope (ξ τ v a σ b : ℝ) := 2*τ*b*test ξ v b - correction ξ v a σ*b
/-- Coefficient of the sign b that cancels when averaging over balanced signs. -/
@[expose] def signed (ξ τ v a σ : ℝ) :=
  τ*high v - tilt ξ v*(1 + free a σ/a)
/-- Sign-independent affine bound in v averaging to 2−ξτ/4 when v has mean one. -/
@[expose] def baseline (ξ τ v : ℝ) := 1+v-ξ*τ/2*(1-v/2)

theorem tilt_limits (hx : 0 ≤ ξ) (hu : ξ ≤ 1/64) :
    0 ≤ tilt ξ v ∧ tilt ξ v ≤ 1/64 := by
  unfold tilt
  split
  · exact ⟨hx,hu⟩
  · constructor <;> norm_num

theorem test_bounds (hb : |b| = 1) (hx : 0 ≤ ξ) (hu : ξ ≤ 1/64) :
    0 ≤ test ξ v b ∧ test ξ v b ≤ 2 := by
  obtain ⟨h,h'⟩ := tilt_limits (v := v) hx hu
  have hb' : |tilt ξ v * b| ≤ 1/64 := by rw [abs_mul,hb,mul_one,abs_of_nonneg h]; exact h'
  obtain ⟨hl,hr⟩ := abs_le.mp hb'
  unfold test high
  split <;> constructor <;> linarith

theorem linear_bounds (a σ : ℝ) : 1/2 ≤ 1 + linear a σ ∧ |linear a σ| ≤ 3/2 := by
  rw [linear,← add_assoc]
  exact coeff_bounds a σ

end PolylogExtractors.Tilt

end

/-! # Turning near equality in the square bound into a polynomial estimate -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

theorem target_scale (hL : 0 ≤ L) (hv : 0 ≤ v) :
    √(L*v)*√v = √L*v := by
  rw [sqrt_mul hL,mul_assoc,mul_self_sqrt hv]

theorem target_gap (ha : 0 ≤ a) (hv : 0 ≤ v) (hσ : σ = √a * √v) (r : ℝ) :
    (|a + √a*r - a| - σ)^2 = a*(v+r^2-2*√v*|r|) := by
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (sqrt_nonneg _),hσ,← mul_sub,
    mul_pow,sq_sqrt ha]
  congr 1
  rw [sub_sq,sq_abs,sq_sqrt hv]
  ring

theorem root_price (ha : 0 ≤ a) (hv : 0 ≤ v) (hσ : σ = √a * √v)
    (hx : 0 ≤ ξ) (hp : ξ*(64*(1+2*σ)) ≤ 1) (hb : |b| = 1) (r : ℝ) (i : ℤ) :
    ξ*b*poly a σ (a+√a*r) ≤
      a*(v+r^2-2*√v*|r|) + |(i:ℝ)-(a+√a*r)| := by
  have hs : 0 ≤ σ := hσ.symm ▸ mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  rw [← target_gap ha hv hσ r,abs_sub_comm (i:ℝ)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,hb,mul_one,abs_of_nonneg hx]
  refine (mul_le_mul_of_nonneg_left (abs_poly_le a σ _ i hs) hx).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hp

theorem scaled_poly (ha : 0 < a) (σ r : ℝ) :
    poly a σ (a+√a*r) = a*(r^2 + linear a σ*(√a*r)/a + free a σ/a) := by
  rw [poly_expand,add_sub_cancel_left,mul_pow,sq_sqrt ha.le,mul_add a,mul_add a,
    mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ ha.ne']
  rfl

end PolylogExtractors.Tilt

end

/-! ## A pointwise saving on rows of moderate mass -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

theorem rounded_bound (ha : 1/4 ≤ a) (hv : 0 ≤ v) (hσ : σ = √a * √v)
    (hx : 0 ≤ ξ) (hp : ξ*(64*(1+2*σ)) ≤ 1) (hb : |b| = 1) (r : ℝ) (i : ℤ) :
    2*√v*|r| ≤ v+r^2 - ξ*b*(r^2 + linear a σ*(√a*r)/a + free a σ/a) +
      4*|(i:ℝ)-(a+√a*r)| := by
  have h : 0 < a := by linarith
  have H := root_price h.le hv hσ hx hp hb r i
  rw [scaled_poly h] at H
  have H' := mul_le_mul_of_nonneg_right ha (abs_nonneg ((i:ℝ)-(a+√a*r)))
  apply le_of_mul_le_mul_left _ h
  linarith only [H,H']

theorem outside (hv : 0 ≤ v) (r : ℝ) :
    2*√v*|r| ≤ low v*v+high v*r^2 := by
  have e := sq_sqrt hv
  have h := sq_abs r
  unfold low high
  split
  · linarith only [e,h,sq_nonneg (4*√v-3*|r|)]
  · linarith only [e,h,sq_nonneg (√v-|r|)]

theorem all_rows (hL : 1/2 ≤ L) (hv : 0 ≤ v) (hσ : σ = √(L*v)*√v)
    (hx : 0 ≤ ξ) (hp : ξ*(64*(1+4*√L)) ≤ 1) (hb : |b| = 1) (r : ℝ) (i : ℤ) :
    2*√v*|r| ≤ low v*v + high v*r^2 -
      tilt ξ v*b*(r^2 + linear (L*v) σ*(√(L*v)*r)/(L*v) + free (L*v) σ/(L*v)) +
      4*|(i:ℝ)-(L*v+√(L*v)*r)| := by
  by_cases z : 1/2 ≤ v ∧ v ≤ 2
  · rw [tilt,ite_eq_left z,low,high,ite_eq_right (not_lt.mpr z.1),
      ite_eq_right (not_lt.mpr z.1),one_mul,one_mul]
    have ha : 1/4 ≤ L*v := by nlinarith [z.1]
    have hs : σ ≤ √L*2 := by
      rw [hσ,target_scale (by linarith) hv]
      exact mul_le_mul_of_nonneg_left z.2 (sqrt_nonneg _)
    exact rounded_bound ha hv hσ hx
      ((mul_le_mul_of_nonneg_left (by linarith only [hs]) hx).trans hp) hb r i
  · rw [tilt,ite_eq_right z,zero_mul,zero_mul,sub_zero]
    exact (outside hv r).trans (le_add_of_nonneg_right (by positivity))

end PolylogExtractors.Tilt

end

/-! ## A bounded first test and a uniform signed saving -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

theorem correction_bound (hL : 1/2 ≤ L) (hx : 0 ≤ ξ) (hu : ξ ≤ 1/64) :
    |correction ξ v (L*v) σ| ≤ 1 := by
  unfold correction
  by_cases h : 1/2 ≤ v ∧ v ≤ 2
  · have ha : 1/4 ≤ L*v := by nlinarith [h.1]
    rw [abs_div,abs_mul,abs_of_nonneg (tilt_limits hx hu).1,
      abs_of_nonneg (show 0 ≤ L*v by linarith),div_le_iff₀ (show 0 < L*v by linarith)]
    have H := mul_le_mul (tilt_limits (v := v) hx hu).2 (linear_bounds (L*v) σ).2
      (abs_nonneg _) (by norm_num)
    linarith
  · rw [tilt,ite_eq_right h,zero_mul,zero_div,abs_zero]
    exact zero_le_one

theorem slope_bound (hb : |b| = 1) (hL : 1/2 ≤ L) (hx : 0 ≤ ξ) (hu : ξ ≤ 1/64)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1/4) : |slope ξ τ v (L*v) σ b| ≤ 2 := by
  have hs := correction_bound (v := v) (σ := σ) hL hx hu
  obtain ⟨h₁,h₂⟩ := test_bounds (v := v) hb hx hu
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,hb,mul_one,mul_one,abs_of_nonneg h₁,
    abs_of_nonneg ht,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith

theorem baseline_le (hv : 0 ≤ v) (hx : 0 ≤ ξ) (hu : ξ ≤ 1/64)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1/4) (a σ : ℝ) :
    low v*v + high v - tilt ξ v*τ*(1 + linear a σ) ≤ baseline ξ τ v := by
  have h : 0 ≤ ξ*τ := mul_nonneg hx ht
  have h' : ξ*τ ≤ (1/64)*(1/4) := mul_le_mul hu ht' ht (by norm_num)
  unfold low high tilt baseline
  rcases lt_or_ge v (1/2) with hv'|hv'
  · rw [ite_eq_left hv',ite_eq_left hv',ite_eq_right (fun z => (not_le.mpr hv') z.1)]
    nlinarith [mul_nonneg h hv]
  rw [ite_eq_right (not_lt.mpr hv'),ite_eq_right (not_lt.mpr hv')]
  rcases le_or_gt v 2 with hs|hs
  · rw [ite_eq_left ⟨hv',hs⟩]
    have hh := mul_le_mul_of_nonneg_left (linear_bounds a σ).1 h
    nlinarith [mul_nonneg h hv]
  · rw [ite_eq_right (fun z => (not_le.mpr hs) z.2)]
    nlinarith [mul_le_mul_of_nonneg_left hs.le h]

end PolylogExtractors.Tilt

end

/-! ## Separating the signed first and second moment tests -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

theorem marked_square (ha : 0 ≤ a) (hb : |b| = 1) (U τ : ℝ) :
    (U+τ*b*√a)^2 = U^2 + 2*τ*b*√a*U + τ^2*a := by
  have h : b^2 = 1 := by rw [← sq_abs,hb,one_pow]
  rw [add_sq,mul_pow,mul_pow,sq_sqrt ha,h]
  ring

theorem marked_right (ha : 0 ≤ a) (U τ b : ℝ) :
    a+√a*(U+τ*b*√a) = (1+τ*b)*a+√a*U := by
  rw [mul_add,mul_left_comm (√a) (τ*b),mul_self_sqrt ha]
  ring

theorem marked_first (ha : 0 ≤ a) (ht : a = 0 → tilt ξ v = 0) (hb : |b| = 1)
    (U τ z : ℝ) :
    tilt ξ v*b*(z*(√a*(U+τ*b*√a))/a) =
    tilt ξ v*z/a*b*√a*U + tilt ξ v*τ*z := by
  by_cases h : a = 0
  · simp only [ht h,zero_mul,zero_div,add_zero]
  have hb' : b^2 = 1 := by rw [← sq_abs,hb,one_pow]
  rw [mul_add (√a),mul_left_comm (√a) (τ*b),mul_self_sqrt ha,mul_add z,
    ← mul_assoc z (τ*b),add_div,mul_div_cancel_right₀ _ h,mul_add]
  have h₁ : tilt ξ v*b*(z*(τ*b)) = tilt ξ v*τ*z := by
    rw [show tilt ξ v*b*(z*(τ*b)) = tilt ξ v*τ*z*b^2 by ring,hb',mul_one]
  rw [h₁]
  ring

theorem decompose (ha : 0 ≤ a) (ht : a = 0 → tilt ξ v = 0) (hb : |b| = 1)
    (σ τ U : ℝ) :
    let r := U+τ*b*√a
    low v*v + high v*r^2 - tilt ξ v*b*(r^2 + linear a σ*(√a*r)/a + free a σ/a) =
    (low v*v+high v - tilt ξ v*τ*(1+linear a σ)) + signed ξ τ v a σ*b +
      test ξ v b*(U^2-(1+τ*b)) + slope ξ τ v a σ b*√a*U + test ξ v b*τ^2*a := by
  dsimp only
  rw [mul_add (tilt ξ v*b),mul_add (tilt ξ v*b),marked_first ha ht hb,marked_square ha hb]
  unfold signed slope test correction
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hb with h|h <;>
    rw [h] <;> ring

end PolylogExtractors.Tilt

end

/-! ## Pointwise quadratic certificate for the last output bit -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

theorem marked_left (hL : 0 < L) (hv : 0 ≤ v) (U τ b : ℝ) :
    2*√v*|U+τ*b*√(L*v)| = 2*√L*|√(L*v)*U/L+τ*b*v| := by
  have e : √v*(U+τ*b*√(L*v)) = √L*(√(L*v)*U/L+τ*b*v) := by
    have e₁ : √L * (√(L*v)*U / L) = √v*U := by
      rw [← mul_div_assoc,← mul_assoc,sqrt_mul hL.le,← mul_assoc,
        mul_self_sqrt hL.le,mul_assoc,mul_div_cancel_left₀ _ hL.ne']
    rw [mul_add,mul_add (√L),e₁,mul_left_comm (√v),mul_comm (√v) (√(L*v)),
      target_scale hL.le hv,mul_left_comm (√L) (τ*b)]
  have e' := congrArg abs e
  rw [abs_mul,abs_mul (√L),abs_of_nonneg (sqrt_nonneg v),abs_of_nonneg (sqrt_nonneg L)] at e'
  rw [mul_assoc,mul_assoc 2 (√L),e']

theorem point (hL : 1/2 ≤ L) (hv : 0 ≤ v)
    (hx : 0 ≤ ξ) (hu : ξ ≤ 1/64) (ht : 0 ≤ τ) (ht' : τ ≤ 1/4)
    (hp : ξ*(64*(1+4*√L)) ≤ 1) (hb : |b| = 1) (U : ℝ) (i : ℤ) :
    let a := L*v
    let σ := √L*v
    2*√L*|√a*U/L+τ*b*v| ≤ baseline ξ τ v + signed ξ τ v a σ*b +
        test ξ v b*(U^2-(1+τ*b)) + slope ξ τ v a σ b*√a*U + 2*τ^2*L*v +
        4*|(i:ℝ)-((1+τ*b)*a+√a*U)| := by
  have h₀ : 0 < L := by linarith
  have ha := mul_nonneg h₀.le hv
  have hzero (z : L*v = 0) : tilt ξ v = 0 := by
    have hw := (mul_eq_zero.mp z).resolve_left h₀.ne'
    rw [hw,tilt,ite_eq_right (by norm_num)]
  have h := all_rows hL hv (target_scale h₀.le hv).symm hx hp hb (U+τ*b*√(L*v)) i
  rw [marked_left h₀ hv,decompose ha hzero hb,marked_right ha] at h
  dsimp only at h ⊢
  refine h.trans (add_le_add_left ?_ _)
  refine add_le_add ?_ ?_
  · gcongr
    exact baseline_le hv hx hu ht ht' _ _
  · rw [mul_assoc _ L v]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (test_bounds hb hx hu).2 (sq_nonneg _)) ha

end PolylogExtractors.Tilt

end

/-! ## Using the two moment inequalities at twice their test radius -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}
variable {Y S C : Type} [Fintype Y] [Fintype S] [Fintype C] {δ : ℝ}

theorem first_test {V : Y → ℝ} {U : Y × S × C → ℝ}
    (h : ∀ Q : Y → S → ℝ, (∀ y s, |Q y s| ≤ 1) →
      |avg (fun z : Y × S × C => Q z.1 z.2.1 * V z.1 * U z)| ≤ δ)
    (Q : Y → S → ℝ) (hq : ∀ y s, |Q y s| ≤ 2) :
    avg (fun z : Y × S × C => Q z.1 z.2.1 * V z.1 * U z) ≤ 2*δ := by
  have ht (y : Y) (s : S) : |Q y s/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hq y s]
  have he := (abs_le.mp (h (fun y s => Q y s / 2) ht)).2
  simp only [div_mul_eq_mul_div,Avg.div] at he
  linarith only [he]

theorem second_test {U : Y × S × C → ℝ} {V : S → ℝ}
    (h : ∀ Q : Y → S → ℝ, (∀ y s, 0 ≤ Q y s ∧ Q y s ≤ 1) →
      avg (fun z : Y × S × C => Q z.1 z.2.1 * U z ^ 2) ≤
      avg (fun z : Y × S × C => Q z.1 z.2.1 * V z.2.1) + δ)
    (Q : Y → S → ℝ) (hq : ∀ y s, 0 ≤ Q y s ∧ Q y s ≤ 2) :
    avg (fun z : Y × S × C => Q z.1 z.2.1 * (U z ^ 2 - V z.2.1)) ≤ 2*δ := by
  have ht (y : Y) (s : S) : 0 ≤ Q y s/2 ∧ Q y s/2 ≤ 1 :=
    ⟨div_nonneg (hq y s).1 (by norm_num),by linarith only [(hq y s).2]⟩
  have he := h (fun y s => Q y s/2) ht
  simp only [div_mul_eq_mul_div,Avg.div] at he
  simp only [mul_sub,Avg.sub]
  linarith only [he]

variable [Nonempty Y] [Nonempty S] [Nonempty C]
omit [Nonempty S] in
theorem signed_avg {mark : S → ℝ} (hm : avg mark = 0) (f : Y → ℝ) :
    avg (fun z : Y × S × C => f z.1 * mark z.2.1) = 0 := by
  rw [Avg.product]
  simp only [Avg.product (X := S) (Y := C),Avg.const,Avg.cmul,hm,mul_zero]

theorem base_avg {V : Y → ℝ} (hm : avg V = 1) (ξ τ : ℝ) :
    avg (fun z : Y × S × C => baseline ξ τ (V z.1)) = 2-ξ*τ/4 := by
  rw [Avg.product]
  simp only [Avg.const,baseline,Avg.sub,Avg.cmul,Avg.div,Avg.add,hm]
  ring

end PolylogExtractors.Tilt

end

/-! ## Averaging the pointwise certificate with explicit error costs -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}
variable {Y S C : Type} [Fintype Y] [Fintype S] [Fintype C] {δ : ℝ}
variable [Nonempty Y] [Nonempty S] [Nonempty C]

theorem saving (hL : 1/2 ≤ L) (hx : 0 ≤ ξ) (hu : ξ ≤ 1/64)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1/4) (hp : ξ*(64*(1+4*√L)) ≤ 1)
    {V : Y → ℝ} {mark : S → ℝ} {U : Y × S × C → ℝ} {Z : Y × S × C → ℤ}
    (hv : ∀ y, 0 ≤ V y) (hm : avg V = 1)
    (hb : ∀ s, |mark s| = 1) (hz : avg mark = 0)
    (hone : ∀ Q : Y → S → ℝ, (∀ y s, |Q y s| ≤ 1) →
      |avg (fun z : Y × S × C => Q z.1 z.2.1 * √(L*V z.1) * U z)| ≤ δ)
    (htwo : ∀ Q : Y → S → ℝ, (∀ y s, 0 ≤ Q y s ∧ Q y s ≤ 1) →
      avg (fun z : Y × S × C => Q z.1 z.2.1 * U z ^ 2) ≤
      avg (fun z : Y × S × C => Q z.1 z.2.1 * (1+τ*mark z.2.1)) + 100*δ)
    (hi : avg (fun z : Y × S × C => |(Z z : ℝ) -
      ((1+τ*mark z.2.1)*(L*V z.1)+√(L*V z.1)*U z)|) ≤ 100*L*δ) :
    2*√L * avg (fun z : Y × S × C =>
      |√(L*V z.1)*U z/L+τ*mark z.2.1*V z.1|) ≤
        2-ξ*τ/4 + 2*τ^2*L + (400*L+202)*δ := by
  have he := Avg.mono (fun z : Y × S × C =>
    point hL (hv z.1) hx hu ht ht' hp (hb z.2.1) (U z) (Z z))
  have h₁ := first_test (V := fun y => √(L*V y)) hone
    (fun y s => slope ξ τ (V y) (L*V y) (√L*V y) (mark s))
    (fun y s => slope_bound (hb s) hL hx hu ht ht')
  have h₂ := second_test (V := fun s => 1+τ*mark s) htwo
    (fun y s => test ξ (V y) (mark s)) (fun y s => test_bounds (hb s) hx hu)
  have h₃ := signed_avg (C := C) hz (fun y => signed ξ τ (V y) (L*V y) (√L*V y))
  have h₄ : avg (fun z : Y × S × C => V z.1) = 1 := by
    rw [Avg.product]
    simp only [Avg.const,hm]
  simp only [Avg.add,Avg.cmul,base_avg hm,h₃,h₄] at he
  linarith only [he,h₁,h₂,hi]

end PolylogExtractors.Tilt

end

/-! ## Absorbing the perturbation, integrality error and rounding in the signed saving -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

variable {x δ : ℝ}

theorem magnitude (hx : 4096 ≤ x) (hc : L ≤ x^2) :
    0 ≤ 1/x^3 ∧ 1/x^3 ≤ 1/64 ∧ 0 ≤ 1/x^10 ∧ 1/x^10 ≤ 1/4 ∧
    1/x^3 * (64*(1+4*√L)) ≤ 1 ∧ 1/x^100 ≤ 1/2 := by
  have h : 1 ≤ x := by linarith
  have h₀ : 0 < x := by linarith
  have hs : √L ≤ x := (sqrt_le_iff.mpr ⟨h₀.le,hc⟩)
  have big (d : ℕ) (hd : 1 ≤ d) : 4096 ≤ x^d :=
    hx.trans (le_self_pow₀ h (by omega))
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num)
    (by linarith only [big 3 (by decide)]),by positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith only [big 10 (by decide)]),
    ?_,one_div_le_one_div_of_le (by norm_num) (by linarith only [big 100 (by decide)])⟩
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one,pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_right (big 2 (by decide)) h₀.le,hx,hs]

theorem residue (hx : 4096 ≤ x) (hc : L ≤ x^2) :
    2*(1/x^10)^2*L + (400*L+202+400*√L+2)*(1/x^100) ≤ (1/x^3)*(1/x^10)/4 := by
  have h : 1 ≤ x := by linarith
  have h₀ : 0 < x := by linarith
  have h₁ : x ≤ x^2 := le_self_pow₀ h (by decide)
  have h₂ : √L ≤ x := sqrt_le_iff.mpr ⟨h₀.le,hc⟩
  have h₃ : 1/x^100 ≤ (1/x^10)^2 := by
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h (by decide))
  have h₄ : 400*L+202+400*√L+2 ≤ 1004*x^2 := by linarith
  have hp : 4096 ≤ x^5 := hx.trans (le_self_pow₀ h (by decide))
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
    (mul_le_mul h₄ h₃ (by positivity) (by positivity))) ?_
  field_simp
  linarith

end PolylogExtractors.Tilt

end
