module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import PEDenseInversion

public section
noncomputable section

/-! # One retained input in a Fourier replacement -/

section

namespace PolylogExtractors.Dense.Spectrum
open Finset Classical

open Tables

variable {J X Y : Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y] {d : ℕ}
  {Z : X → Y → Vec J d} {W : X → Y → ℝ} {j : J} {ε : ℝ}

/-- The weight W includes the source probabilities and any event restriction. -/
@[expose] def Bias (W : X → Y → ℝ) (Z : X → Y → Vec J d) (j : J) (ε : ℝ) : Prop :=
  ∀ ξ, ξ j ≠ 0 → Rect (fun x y => W x y * ψ ξ (Z x y)) ε

omit [DecidableEq J] in
theorem Bias.swap (h : Bias W Z j ε) :
    Bias (fun y x => W x y) (fun y x => Z x y) j ε := by
  intro ξ hn u v hu hv
  rw [sum_comm]
  simpa only [mul_comm (u _) (v _)] using h ξ hn v u hv hu

theorem Bias.test (h : Bias W Z j ε) (he : 0 ≤ ε) {T : Y → Vec J d → ℝ}
    (ht : ∀ y, Weight (T y)) :
    Rect (fun x y => W x y *
      (T y (Z x y) - avg fun w => T y (Function.update (Z x y) j w)))
      (2^(Fintype.card J*d)*ε) := by
  intro u v hu hv
  simp_rw [centered]
  simp only [mul_sum]
  rw [show (∑ x, ∑ y, ∑ ξ, u x*v y *
      (W x y * (if ξ j = 0 then 0 else coef (T y) ξ * ψ ξ (Z x y)))) =
      ∑ ξ, ∑ x, ∑ y, u x*v y *
        (W x y * (if ξ j = 0 then 0 else coef (T y) ξ * ψ ξ (Z x y))) by
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun ξ x => ∑ y, u x*v y *
        (W x y * (if ξ j = 0 then 0 else coef (T y) ξ * ψ ξ (Z x y))))]
      exact sum_congr rfl fun x _ => sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hc : (Fintype.card (Vec J d) : ℝ) = 2^(Fintype.card J*d) := by
    simp [Vec,Mosaic.Row,Word,ZMod.card,pow_mul,Nat.mul_comm]
  rw [← hc, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun ξ _ => ?_
  by_cases hz : ξ j = 0
  · simpa [hz] using he
  have hc' : Weight (fun y => coef (T y) ξ) := fun y => weight (ht y) ξ
  refine le_trans (le_of_eq ?_) (h ξ hz u _ hu (Amplify.weight_mul hv hc'))
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [ite_eq_right hz]
  ring

end PolylogExtractors.Dense.Spectrum

end

/-! ## Observation levels expanded on one part -/

section

namespace PolylogExtractors.Dense
open Finset Classical Tables

variable {X Y X' Y' : Type} {w : ℕ} {P : X → Y → Prop} {S : Set Y}

theorem Level.pull (h : Level P S w) (f : X' → X) (g : Y' → Y)
    {S' : Set Y'} (hs : ∀ y ∈ S', g y ∈ S) :
    Level (fun x y => P (f x) (g y)) S' w := by
  obtain ⟨I,t,c,A,B,hc,hA,hB,he⟩ := h
  exact ⟨I,t,c,fun i x => A i (f x),fun i y => B i (g y),hc,
    fun i x => hA i _,fun i y => hB i _,fun x y hy => he _ _ (hs y hy)⟩

variable [Fintype X] [Fintype Y] {W : X → Y → ℝ} {ε : ℝ}

theorem Level.rect (h : Level P S w) [∀ x y, Decidable (P x y)]
    (hs : ∀ x y, y ∉ S → W x y = 0) (H : Rect W ε) (he : 0 ≤ ε) :
    Rect (fun x y => if P x y then W x y else 0) (2^w * ε) := by
  obtain ⟨I,t,c,A,B,hc,hA,hB,eq⟩ := h
  intro u v hu hv
  have e (x y) : u x*v y*(if P x y then W x y else 0) =
      ∑ i, c i * ((u x*A i x)*(v y*B i y)*W x y) := by
    by_cases hy : y ∈ S
    · have h' := congrArg (fun z => u x*v y*(z*W x y)) (eq x y hy)
      simp only [sum_mul,mul_sum] at h'
      refine Eq.trans ?_ (h'.trans ?_)
      · by_cases hp : P x y <;> simp [hp]
      exact sum_congr rfl fun i _ => by ring
    · simp [hs x y hy]
  simp_rw [e]
  have E (x) : (∑ y, ∑ i, c i*((u x*A i x)*(v y*B i y)*W x y)) =
      ∑ i, ∑ y, c i*((u x*A i x)*(v y*B i y)*W x y) := sum_comm
  simp_rw [E]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc he)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp only [← mul_sum, abs_mul]
  exact mul_le_mul_of_nonneg_left (H _ _ (Amplify.weight_mul hu (hA i))
    (Amplify.weight_mul hv (hB i))) (abs_nonneg _)

end PolylogExtractors.Dense

end

/-! ## The second argument chooses its class and the local test -/

section

namespace PolylogExtractors.Dense
open Finset Classical

variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I] {m k a : ℕ} {ε : ℝ}

theorem disclose (c : Word m → I) (F : X → Word m → ℝ)
    (hc : Fintype.card I * 2^(k+a) ≤ 2^m) (hw : ∀ x, Weight (F x)) (he : 0 ≤ ε)
    (H : ∀ i η, Source η k → (∀ y, η y ≠ 0 → c y = i) →
      |∑ x, ∑ y, flat univ x * η y * F x y| ≤ ε) :
    |avg fun x => avg (F x)| ≤ ε+1/(2:ℝ)^a := by
  rw [Avg.interchange]
  refine by_part c _ hc (fun y => (Avg.abs_le _).trans (Avg.le fun x => hw x y)) he ?_
  intro i η h e
  refine le_trans (le_of_eq ?_) (H i η h e)
  rw [sum_comm]
  simp only [mul_comm (flat univ _) (η _),mul_assoc,← mul_sum,flat_avg]

end PolylogExtractors.Dense

end

/-! ## Cell laws for one dense disclosed input -/

section

namespace PolylogExtractors.Dense
open Classical

abbrev cellDomain (γ : ℝ) (C : ℕ) :=
  {p : CellCase // 1 ≤ p.n ∧ 2*p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧
    ((1:ℝ)/2+γ)*p.n ≤ p.k₂ ∧ 4 ≤ p.H ∧ C*cellCharge p ≤ p.k₁}

@[expose] def cellWorks (γ : ℝ) (p : CellCase) (F : JointCells.Output p .sum) : Prop :=
  p.u+p.r ≤ p.small ∧ ∀ (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)
    (A : JointCells.Obs p) (c : Word p.k₂ → Word (width γ p.n)), OnParts c A p.ρ →
    JointCells.Represents p .sum A (distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag .sum y,A x y)) (fun x y => F (read .sum (X x) (Y y))))

/-- The same program on every pair of flat supports, all partitions and all level tests. -/
@[expose] def cells (γ : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ Construct (fun i : cellDomain γ C => i.val.n)
    (fun i => i.val.length .sum i.val.r)
    (fun i => i.val.args ++ [i.val.r,i.val.H])
    (fun i => cellWorks γ i.val)

end PolylogExtractors.Dense

end

/-! ## The distinguished Artin–Schreier constant of the trinomial field -/

section

namespace PolylogExtractors.Dense.Binary
open Polynomial Tower Finset Classical

variable {F : Type} [Field F] [CharP F 2]

private theorem fourth (c x : F) (hc : c^2=1+c) (hx : x^2 = c+x) : x^4=x+1 := by
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul,hx,show (2:ℕ) = 2^1 by rfl,add_pow_char_pow,pow_one,hc]
  rw [hx,← add_assoc,add_assoc 1 c c,CharTwo.add_self_eq_zero,add_zero,add_comm]

private theorem iterate (x : F) (hx : x^4=x+1) (k : ℕ) :
    x^(4^(2*k+1)) = x+1 := by
  have hx' : x^(4^2)=x := by
    rw [show (4:ℕ)^2 = 4*4 by rfl,pow_mul,hx,show (4:ℕ)=2^2 by rfl,add_pow_char_pow,one_pow]
    change x^4+1 = x
    rw [hx,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [show 2*(k+1)+1=2+(2*k+1) by omega,pow_add,pow_mul,hx',ih]

theorem binary (F : Type) [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

theorem artin (j : ℕ) : ∀ r : K j, r^2 ≠ alpha j ^ q j + r := by
  intro r hr
  let _ := binary (K j)
  have hc : (alpha j ^ q j)^2 = 1 + alpha j ^ q j := by
    rw [← pow_mul,mul_comm,← deg,top]
  obtain ⟨k,hk⟩ : Odd (q j) := Odd.pow (by decide : Odd 3)
  have he : r ^ (Fintype.card (K j)) = r+1 := by
    rw [Tower.card,deg,pow_mul,hk]
    exact iterate _ (fourth _ _ hc hr) k
  rw [FiniteField.pow_card] at he
  exact one_ne_zero (add_left_cancel (he.symm.trans (add_zero r).symm))

theorem independent (j : ℕ) (P : (ZMod 2)[X]) (hn : P ≠ 0) (hd : P.natDegree < deg j) :
    aeval (alpha j) P ≠ 0 := by
  rw [alpha, AdjoinRoot.aeval_eq]
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic j) hn (by rwa [size])

end PolylogExtractors.Dense.Binary

end

/-! ## Fields with binary coordinates and a low-degree evaluation guarantee -/

section

namespace PolylogExtractors.Dense.Binary
open Polynomial Tower Finset Classical

namespace View

variable (v : View)

instance : CharP v.F 2 := binary v.F
instance : Fintype v.F := Fintype.ofEquiv _ v.coord.symm.toEquiv

theorem card : Fintype.card v.F = 2^v.len := by
  rw [Fintype.card_congr v.coord.toEquiv]
  simp [Word, ZMod.card]

@[expose] def code (x : v.F) : ℕ := number (v.coord x)

end View

@[expose] def base (j : ℕ) : View where
  F := K j
  len := deg j
  width := deg j
  coord := bits j
  c := alpha j ^ q j
  θ := alpha j
  nonsplit := artin j
  free := independent j

end PolylogExtractors.Dense.Binary

end

/-! ## One binary quadratic extension -/

section

namespace PolylogExtractors.Dense.Binary
open Polynomial Tower Finset Classical

namespace View

variable (v : View)

abbrev E := QuadraticAlgebra v.F v.c 1

instance : Fact (∀ r : v.F, r^2 ≠ v.c + 1*r) := ⟨by simpa only [one_mul] using v.nonsplit⟩

theorem higher (z : v.E) : z^2 ≠ (⟨0,v.c⟩ : v.E)+z := by
  intro hz
  have e := congrArg QuadraticAlgebra.im hz
  simp only [pow_two,QuadraticAlgebra.im_mul,QuadraticAlgebra.im_add,one_mul,
    mul_comm z.re z.im,CharTwo.add_self_eq_zero,zero_add] at e
  exact v.nonsplit z.im ((pow_two _).trans e)

@[expose] def doubling : v.E ≃ₗ[ZMod 2] Word (v.len+v.len) :=
  let e := ((QuadraticAlgebra.equivProd v.c 1).trans
    (v.coord.toEquiv.prodCongr v.coord.toEquiv)).trans (Fin.appendEquiv v.len v.len)
  { e with
    map_add' := by
      intro x y
      change Fin.append (v.coord (x.re+y.re)) (v.coord (x.im+y.im)) =
        Fin.append (v.coord x.re) (v.coord x.im) + Fin.append (v.coord y.re) (v.coord y.im)
      funext i
      cases i using Fin.addCases <;> simp only [map_add,Pi.add_apply,
        Fin.append_left,Fin.append_right]
    map_smul' := by
      intro r x
      change Fin.append (v.coord (r • x.re)) (v.coord (r • x.im)) =
        r • Fin.append (v.coord x.re) (v.coord x.im)
      funext i
      cases i using Fin.addCases <;> simp only [map_smul,Pi.smul_apply,
        Fin.append_left,Fin.append_right] }

theorem free_next (P : (ZMod 2)[X]) (hn : P ≠ 0) (hw : P.natDegree < v.width) :
    aeval (algebraMap v.F v.E v.θ) P ≠ 0 := by
  let e : v.F →ₐ[ZMod 2] v.E := IsScalarTower.toAlgHom (ZMod 2) v.F v.E
  change aeval (e v.θ) P ≠ 0
  rw [aeval_algHom, AlgHom.comp_apply]
  exact (map_ne_zero_iff e e.injective).mpr (v.free P hn hw)

@[expose] def extend : View where
  F := v.E
  len := v.len+v.len
  width := v.width
  coord := v.doubling
  c := ⟨0,v.c⟩
  θ := algebraMap v.F v.E v.θ
  nonsplit := v.higher
  free := v.free_next

end View

end PolylogExtractors.Dense.Binary

end

/-! ## A bounded tower of successive quadratic extensions -/

section

namespace PolylogExtractors.Dense.Binary
open Polynomial Tower Finset Classical

@[expose] def tower (j : ℕ) : ℕ → View
  | 0 => base j
  | r+1 => (tower j r).extend

theorem tower_width (j r : ℕ) : (tower j r).width = deg j := by
  induction r with
  | zero => rfl
  | succ _ ih => exact ih

theorem tower_len (j r : ℕ) : (tower j r).len = 2^r * deg j := by
  induction r with
  | zero => simp [tower,base]
  | succ r ih =>
    change (tower j r).len + (tower j r).len = _
    rw [ih,pow_succ]
    ring

namespace View

variable (v : View)

theorem mul_im (x y : v.E) :
    (x*y).im = x.re*y.im + x.im*y.re + x.im*y.im := by
  rw [QuadraticAlgebra.im_mul,one_mul]

@[expose] def denom (x : v.E) := x.re*x.re + x.re*x.im + v.c*x.im*x.im

theorem norm (x : v.E) : x.norm = v.denom x := by
  rw [QuadraticAlgebra.norm_def,one_mul,CharTwo.sub_eq_add]
  rfl

theorem inv_re (x : v.E) :
    (x⁻¹).re = (v.denom x)⁻¹ * (x.re+x.im) := by
  change ((x.norm)⁻¹ • star x).re = _
  rw [v.norm,QuadraticAlgebra.re_smul,smul_eq_mul,QuadraticAlgebra.re_star,one_mul]

theorem inv_im (x : v.E) :
    (x⁻¹).im = (v.denom x)⁻¹ * x.im := by
  change ((x.norm)⁻¹ • star x).im = _
  rw [v.norm,QuadraticAlgebra.im_smul,smul_eq_mul,QuadraticAlgebra.im_star,CharTwo.neg_eq]

end View

end PolylogExtractors.Dense.Binary

end

/-! ## Uniform field operations on input-indexed domains -/

section

namespace PolylogExtractors.Dense.Binary
open Tower Finset

abbrev Eval {X : Type} (n : X → ℕ) (v : X → ℕ → ℕ) (T : X → View)
    (a : (x : X) → (T x).F) := Program n v (fun x => (T x).code (a x))

structure Usable {X : Type} (n : X → ℕ) (v : X → ℕ → ℕ) (T : X → View) : Prop where
  len : Small n v (fun x => (T x).len)
  shift : Eval n v T (fun x => (T x).c)
  root : ∀ {r : X → ℕ}, Program n v r → Eval n v T (fun x => (T x).θ ^ r x)
  mul : ∀ {a b}, Eval n v T a → Eval n v T b → Eval n v T (fun x => a x * b x)
  inv : ∀ {a}, Eval n v T a → Eval n v T (fun x => (a x)⁻¹)

namespace Usable

variable {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {T : X → View}
  {a b : (x : X) → (T x).F} {j : X → ℕ}

theorem initial (s : Small n v (fun x => q (j x))) :
    Usable n v (fun x => base (j x)) := by
  refine ⟨s.degree, Program.rootPow s s.p,fun hr => Program.rootPow s hr,?_,?_⟩
  · exact fun {a b} ha hb => Program.mulK (a:=a) (b:=b) s ha hb
  · exact fun {a} ha => MultiShift.inverse_program (a:=a) s ha

theorem add (h : Usable n v T) (ha : Eval n v T a) (hb : Eval n v T b) :
    Eval n v T (fun x => a x + b x) := by
  have r := Program.binarySum (a := fun x => (T x).coord (a x))
    (b := fun x => (T x).coord (b x)) h.len ha hb
  exact r.agree fun x => by rw [View.code, map_add]

theorem zero : Eval n v T (fun _ => 0) :=
  (Program.const 0).agree fun _ => by simp [View.code,number]

theorem congr (ha : Eval n v T a) (e : ∀ x, a x = b x) : Eval n v T b :=
  ha.agree fun x => congrArg (T x).code (e x)

end Usable

end PolylogExtractors.Dense.Binary

end
