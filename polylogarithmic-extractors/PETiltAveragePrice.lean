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

abbrev size (z : I → ListCase) (x : Calls (fun i => (z i).n)) := (z x.1).n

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
    (fit : ∀ {J R : ℕ}, 1 ≤ J → 1 ≤ R →
      ∃ C C₁ : ℕ, 1 ≤ C ∧ 1 ≤ C₁ ∧ ∀ (v : ListCase) (mode : Mode),
        Valid A C v → let p : Plan := ⟨v,mode,C₁⟩
        p.Setup ∧ sufficient A p.n (p.m/4) p.ρ (J * p.need.price) ∧
          R*(p.u+3)*readRatio (p.u+3) (p.m-3*p.u) ≤ p.d) :
    Construction A := by
  obtain ⟨kit⟩ := kit_of seed staggered_reads
  obtain ⟨C,C₁,hc,hc₁,w⟩ := fit kit.hj kit.hc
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

@[expose] def linear (a σ : ℝ) := offset (a+σ) + offset (a-σ)
@[expose] def free (a σ : ℝ) := (offset (a+σ)-σ)*(offset (a-σ)+σ)

@[expose] def low (v : ℝ) : ℝ := if v < 1/2 then 4/3 else 1
@[expose] def high (v : ℝ) : ℝ := if v < 1/2 then 3/4 else 1
@[expose] def tilt (ξ v : ℝ) : ℝ := if 1/2 ≤ v ∧ v ≤ 2 then ξ else 0

@[expose] def test (ξ v b : ℝ) := high v - tilt ξ v*b
@[expose] def correction (ξ v a σ : ℝ) := tilt ξ v * linear a σ / a
@[expose] def slope (ξ τ v a σ b : ℝ) := 2*τ*b*test ξ v b - correction ξ v a σ*b
@[expose] def signed (ξ τ v a σ : ℝ) :=
  τ*high v - tilt ξ v*(1 + free a σ/a)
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
