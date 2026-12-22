module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import PEAdvanceLast

public section
noncomputable section

/-! # The only unprescribed word in the final centered test -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)
variable (E : Word w →ₗ[𝔽] Word m)
variable (P : A.Index → Prop) (f : Y → Word m → (Fin r → Word m) → ℝ)

/-- Apply the final linear map to the actual long answer at mark `j`. -/
@[expose] def result (x : X) (y : Y) (j : Marks r) :=
  E (A.words R O (A.log.atPair x y) j (U x y))

/-- Test a candidate output against recorded rivals only on safe histories satisfying `P`. -/
@[expose] def terminal (S : X → Finset (Word n)) (J q : ℕ)
    (i : A.Index × Bundle r w) (x : X) (y : Y) (z : Word m) : ℝ :=
  (if P i.1 ∧ A.safe R O (S x) J q i.1 univ then 1 else 0) *
    f y z (fun j => E (i.2 (some j)))

theorem terminal_bound (e : Excludes S h μ U)
    (J q : ℕ) (hi : Function.Injective (Flat.transpose E))
    (hc : A.room w h) (hm : m ≤ d)
    (hf : ∀ y z b, |f y z b| ≤ 1) (hz : ∀ y b, ∑ z, f y z b = 0) :
    let L := A.last R O
    |∑ x, ∑ y, μ x y * A.terminal R O E P f S J q (L.atPair x y) x y
      (A.result R O E x y none)| ≤ 1/(2:ℝ)^(h/2) := by
  refine le_trans ((A.last R O).transfer e
    (fun i => E.comp (A.words R O i.1 none)) (A.terminal R O E P f S J q) ?_ ?_ ?_)
    (A.room_last hm hc)
  · intro i
    refine Separated.right (f := fun y z => f y z (fun j => E (i.2 (some j))))
      (fun y z => hf y z _) ?_
    intro x
    by_cases t : P i.1 ∧ A.safe R O (S x) J q i.1 univ <;> simp [t]
  · intro i x y
    simp only [terminal,← mul_sum,hz,mul_zero]
  · rintro i x y _ ⟨z,hn⟩
    refine A.last_clear R O (J := J) (q := q) ?_ hi
    by_contra hbad
    simp [terminal,hbad] at hn

end Stage

end PolylogExtractors.Comparison

end

/-! ## The deterministic iteration on one input -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Reads
variable (R : Reads l w d)

/-- Use the long answer's head as the key for reading that same answer. -/
@[expose] def nextKey (z : Word l) (a : Word d) :=
  let W := R.draw a z
  R.short (R.head W) W

/-- Key after iterating on the same input from initial key `a`. -/
@[expose] def run (z : Word l) (a : Word d) : ℕ → Word d
  | 0 => a
  | t+1 => R.nextKey z (run z a t)

/-- Project the long answer obtained after `t` key updates. -/
@[expose] def output (E : Word w →ₗ[𝔽] Word m) (t : ℕ) (z : Word l) (a : Word d) :=
  E (R.draw (R.run z a t) z)

end Reads

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

theorem key_run (t : ℕ) (x : X) (y : Y) (j : Marks r) :
    (A.iter R O t).actual x y j =
      R.run (O j (U x y)) (A.actual x y j) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iter,Reads.run,Reads.nextKey,evolve,ih]

theorem result_run (E : Word w →ₗ[𝔽] Word m) (t : ℕ) (x : X) (y : Y) (j : Marks r) :
    (A.iter R O t).result R O E x y j =
      R.output E t (O j (U x y)) (A.actual x y j) := by
  rw [Reads.output,← A.key_run R O t x y j]
  rfl

end Stage

end PolylogExtractors.Comparison

end

/-! ## Iteration stores only the current key -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance
variable {N : X → ℕ} {F : X → ℕ → ℕ} {i : X → Cases}

theorem Input.run (u : Input N F i) (s : Supply)
    {z : (x : X) → Word (len (i x).val)} {a : (x : X) → Word (D (i x).val)}
    (hz : Program N F (fun x => number (z x))) (ha : Program N F (fun x => number (a x))) :
    Program N F (fun x => number ((reader (i x) s).run (z x) (a x) (rounds (i x).val.T))) := by
  let t := fun x => rounds (i x).val.T
  let st := fun x j => number ((reader (i x) s).run (z x) (a x) j)
  have space : Program.Space N t st :=
    Program.Space.width u.size.b fun _ _ _ => Place.number_bound _
  apply Program.loop st u.steps.p u.steps.b ha space
  let k := fun j : Steps t => (reader (i j.1) s).run (z j.1) (a j.1) j.2.val
  have hs : Program (fun j : Steps t => N j.1) (Program.localFile F t st)
      (fun j => number (k j)) := Program.state space
  have u' := u.up t st
  have hb := u'.draw s (z := fun j => z j.1) (a := k) hs (hz.up t st)
  exact u'.short s (y := fun j => (reader (i j.1) s).draw (k j) (z j.1)) hb

end Balance

end PolylogExtractors.Comparison

end

/-! ## From joint characters to a pair of words -/

section

open Classical

namespace PolylogExtractors.AdviceLift

open Finset History Shift

variable {m n l t p d a b r k : ℕ}

open Fourier

theorem atom (x y : Word d) :
    (if x = y then (1:ℝ) else 0) = avg fun w => phase w x * phase w y := by
  rw [avg,orth]
  exact (mul_div_cancel_left₀ _ (by positivity)).symm

theorem centered (x y : Word d) :
    ((if x = y then (1:ℝ) else 0) - 1/2^d) =
      avg fun w => if w = 0 then 0 else phase w x * phase w y := by
  have e (w : Word d) : (if w = 0 then 0 else phase w x * phase w y) =
      phase w x * phase w y - (if w = 0 then (1:ℝ) else 0) := by
    by_cases a : w = 0
    · simp [a,phase,sign]
    · simp [a]
  simp only [e,Avg.sub]
  rw [atom]
  congr 1
  simp [avg]

end PolylogExtractors.AdviceLift

end

/-! ## A single affine label costs nothing for uniform character bounds -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- Every normalized Walsh coefficient, including the constant term, has magnitude at most ε. -/
@[expose] def SmallBias (F : Word n → ℝ) (ε : ℝ) : Prop :=
  ∀ c, |avg fun z => phase c z * F z| ≤ ε

theorem SmallBias.pin {F : Word n → ℝ} {ε : ℝ}
    (hf : SmallBias F ε) {P : Word n → Word p} (hP : AffineWord P) (t : Word p) :
    SmallBias (fun z => if P z = t then F z else 0) ε := by
  intro c
  have ht (z : Word n) : phase c z * (if P z = t then F z else 0) =
      avg fun a => (phase a (P z) * phase a t) * (phase c z * F z) := by
    rw [Avg.mulc,← AdviceLift.atom]
    split <;> simp
  simp only [ht]
  rw [Avg.interchange]
  refine (Avg.abs_le _).trans (Avg.le fun a => ?_)
  obtain ⟨L,b,h⟩ := hP
  have eq (z : Word n) : (phase a (P z) * phase a t) * (phase c z * F z) =
      (phase a b * phase a t) * (phase (Flat.transpose L a + c) z * F z) := by
    rw [h,Fourier.sum_input,Fourier.add,Flat.transpose_eval]
    ac_rfl
  simp only [eq,Avg.cmul,abs_mul,Fourier.abs_phase,mul_one,one_mul]
  exact hf _

end PolylogExtractors.Comparison

end

/-! ## Two successive Walsh expansions on the key outputs -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

theorem SmallBias.mix {ε : ℝ} (he : 0 ≤ ε) (F : Word n → Word d)
    (w : Word n → ℝ) (f : Word d → ℝ) (hf : Weight f)
    (h : ∀ a, hat f a ≠ 0 → SmallBias (fun z => w z * phase a (F z)) ε) :
    SmallBias (fun z => w z * f (F z)) ((2:ℝ)^d * ε) := by
  intro c
  let g (a : Word d) (z : Word n) := hat f a * (phase c z * (w z * phase a (F z)))
  have eq (z : Word n) : phase c z * (w z * f (F z)) = ∑ a, g a z := by
    rw [inversion f (F z),mul_sum,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    unfold g
    ac_rfl
  simp only [eq,Avg.sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun a _ =>
    show |avg (g a)| ≤ ε from ?_)).trans ?_)
  swap
  · simp
  by_cases ha : hat f a = 0
  · simpa [g,ha,avg] using he
  rw [show avg (g a) = hat f a * avg (fun z => phase c z * (w z * phase a (F z))) from
    Avg.cmul _ _,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hat_abs hf a)).trans (h a ha c)

theorem from_characters {ε : ℝ} (he : 0 ≤ ε) (F G : Word n → Word d)
    (h : ∀ a : Word d, a ≠ 0 → ∀ b : Word d,
       SmallBias (fun z => phase a (F z) * phase b (G z)) ε)
    (f : Word d → Word d → ℝ) (hf : ∀ z, Weight (fun a => f a z))
    (hz : ∀ z, ∑ a, f a z = 0) :
    SmallBias (fun z => f (F z) (G z)) ((2:ℝ)^d * (2^d * ε)) := by
  intro c
  let g (a : Word d) (z : Word n) :=
    phase c z * (phase a (F z) * hat (fun t => f t (G z)) a)
  have eq (z : Word n) : phase c z * f (F z) (G z) = ∑ a, g a z := by
    have H := inversion (fun t => f t (G z)) (F z)
    rw [H,mul_sum]
    exact sum_congr rfl fun a _ => by unfold g; rw [mul_comm (hat _ _)]
  simp only [eq,Avg.sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun a _ =>
    show |avg (g a)| ≤ 2^d * ε from ?_)).trans ?_)
  swap
  · simp
  by_cases ha : a = 0
  · have hz' (z : Word d) : hat (fun t => f t z) 0 = 0 := hat_zero (hz z)
    simp only [g,ha,hz',mul_zero,avg,sum_const_zero,zero_div,abs_zero]
    positivity
  exact SmallBias.mix he G (fun z => phase a (F z))
    (fun t => hat (fun u => f u t) a) (fun z => hat_abs (hf z) a) (fun b _ => h a ha b) c

end PolylogExtractors.Comparison

end

/-! ## Two steps in the binary field tower -/

section

namespace PolylogExtractors.Arc

open Tower

/-- View the larger field as an algebra via the specified embedding. -/
@[expose, instance_reducible] def extAlg (j : ℕ) : Algebra (K j) (K (j+2)) :=
  (Vertex.embed j 2).toAlgebra

attribute [local instance] extAlg

theorem theta_pow_nine (j : ℕ) :
    alpha (j+2) ^ 9 = algebraMap (K j) (K (j+2)) (alpha j) :=
  (Vertex.generator j 2).symm

/-- Split a power into a scalar and a power of degree below nine. -/
theorem theta_pow_reduce (j n : ℕ) :
    alpha (j+2) ^ n = (alpha j ^ (n / 9)) • (alpha (j+2) ^ (n % 9)) := by
  rw [Algebra.smul_def, map_pow, ← theta_pow_nine, ← pow_mul, ← pow_add,
    add_comm (9 * _), Nat.mod_add_div]

theorem rel_finrank (j : ℕ) : Module.finrank (K j) (K (j+2)) = 9 := by
  have h := Module.card_eq_pow_finrank (K := K j) (V := K (j+2))
  rw [Tower.card, Tower.card, ← pow_mul] at h
  apply Nat.eq_of_mul_eq_mul_left (degree_pos j)
  rw [← Nat.pow_right_injective (by decide : 2 ≤ 2) h, deg, deg, q, q, pow_add, ← mul_assoc]
  rfl

end PolylogExtractors.Arc

end

/-! ## Relative power coordinates over the smaller field -/

section

namespace PolylogExtractors.Arc

open Tower

attribute [local instance] extAlg

theorem relBasis_span (j : ℕ) :
    ⊤ ≤ Submodule.span (K j) (Set.range fun i : Fin 9 => alpha (j+2) ^ i.val) := by
  intro x _
  rw [Tower.expand x]
  apply Submodule.sum_mem
  intro i _
  rcases Bit.cases (bits (j+2) x i) with h | h
  · rw [h, zero_smul]
    exact Submodule.zero_mem _
  rw [h, one_smul, theta_pow_reduce]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨i.val % 9, Nat.mod_lt _ (by decide)⟩, rfl⟩

/-- The first nine powers span by reduction of the absolute binary basis. -/
@[expose] def relBasis (j : ℕ) : Module.Basis (Fin 9) (K j) (K (j+2)) :=
  basisOfTopLeSpanOfCardEqFinrank (fun i : Fin 9 => alpha (j+2) ^ i.val)
    (relBasis_span j) (by rw [Fintype.card_fin, rel_finrank])

theorem relBasis_apply (j : ℕ) (i : Fin 9) : relBasis j i = alpha (j+2) ^ i.val := by
  rw [relBasis, coe_basisOfTopLeSpanOfCardEqFinrank]

theorem relBasis_coord_pow (j n : ℕ) (i : Fin 9) :
    (relBasis j).coord i (alpha (j+2) ^ n) =
      if n % 9 = i.val then alpha j ^ (n / 9) else 0 := by
  let r : Fin 9 := ⟨n % 9, Nat.mod_lt _ (by decide)⟩
  have hr : relBasis j r = alpha (j+2) ^ (n % 9) := relBasis_apply j r
  rw [theta_pow_reduce, ← hr, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp [r, Fin.ext_iff, eq_comm]

/-- The coefficient of one in the relative power basis. -/
@[expose] def ct (j : ℕ) : K (j+2) →ₗ[K j] K j := (relBasis j).coord 0

theorem ct_theta_pow (j n : ℕ) :
    ct j (alpha (j+2) ^ n) = if n % 9 = 0 then alpha j ^ (n / 9) else 0 :=
  relBasis_coord_pow j n 0

theorem ct_one (j : ℕ) : ct j 1 = 1 := by
  simpa using ct_theta_pow j 0

end PolylogExtractors.Arc

end
