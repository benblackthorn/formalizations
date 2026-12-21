module

public import PEMultiShiftDimension
import PESurplusGeneral

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → bit

/-! # Binomial multiplicity at all accessible orders -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

open MultiShift

theorem choose_bound {d r s : ℕ} (hs : j ≤ s) (hr : r ≤ 2^d*s) :
    (r.choose j : ℝ) ≤ 2^(d*s+2*s) := by
  let x : ℝ := 1/2^d
  have hx : 0 < x := by unfold x; positivity
  have ht : (r.choose j : ℝ)*x^j ≤ Real.exp ((r:ℝ)*x) := by
    by_cases h : j ≤ r
    · rw [Real.exp_natCast_mul]
      refine le_trans (b := (x+1)^r) ?_
        (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _)
      rw [add_pow]
      refine le_trans (le_of_eq ?_) (single_le_sum
        (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le h)))
      rw [one_pow,mul_one,mul_comm]
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Nat.cast_zero,zero_mul]
      exact (Real.exp_pos _).le
  have hrx : (r:ℝ)*x ≤ s := by
    rw [show x=1/2^d by rfl,mul_one_div,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hr
  have he : Real.exp (s:ℝ) ≤ (2:ℝ)^(2*s) := by
    rw [← mul_one (s:ℝ),Real.exp_natCast_mul,pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_one_lt_three.le.trans (by norm_num)) _
  have h := ht.trans ((Real.exp_le_exp.mpr hrx).trans he)
  rw [show x=1/2^d by rfl,div_pow,one_pow,← pow_mul,mul_one_div,div_le_iff₀ (by positivity),
    ← pow_add] at h
  exact h.trans (pow_le_pow_right₀ one_le_two
    (by have := Nat.mul_le_mul_left d hs; omega))

theorem pairs_cost {p : Plan} (hp : p.Valid) (hj : j ≤ 2^p.t) :
    ((2^p.b:ℕ).choose j : ℝ) ≤ 2^(6*p.A) := by
  have hr : 2^p.b ≤ 2^(p.b-p.t)*2^p.t := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (choose_bound hj hr).trans (pow_le_pow_right₀ one_le_two ?_)
  rw [Nat.mul_comm (p.b-p.t),Nat.mul_sub]
  have := hp.scales
  have := hp.suffix
  omega

theorem tests_cost {p : Plan} (hp : p.Valid) {u : ℕ} (hu : u ≤ p.b) (hj : j ≤ 2^p.t) :
    j * (u+4) ≤ 1000*p.L := by
  refine le_trans (Nat.mul_le_mul hj (Nat.add_le_add_right hu 4)) ?_
  rw [Nat.mul_add]
  have := hp.suffix
  have := hp.scales
  have h₂ := Nat.mul_le_mul_right p.t hp.scales
  have := p.L_low
  have hs := p.L_scales
  rw [Nat.mul_assoc] at hs
  rw [Nat.mul_assoc] at h₂
  omega

end PolylogExtractors.Matched

end

/-! ## A binary layout with explicit offsets -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

@[expose] def glue (e : l+m=n) (x : Word l) (y : Word m) : Word n :=
  Strip.relabel e (Fin.append x y)

theorem head_glue (e : l+m=n) (x : Word l) (y : Word m) :
    window l 0 (glue e x y) = x := by
  subst n
  funext i
  have h := Window.get (Fin.append x y) (Fin.castAdd m i)
  rw [Fin.append_left] at h
  rw [window,zero_add]
  exact h

theorem tail_glue (e : l+m=n) (x : Word l) (y : Word m) :
    window m l (glue e x y) = y := by
  subst n
  funext i
  exact (Window.get (Fin.append x y) (Fin.natAdd l i)).trans (Fin.append_right _ _ i)

theorem uncut (e : l+m=n) (x : Word n) : glue e (window l 0 x) (window m l x) = x := by
  subst n
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv l m).surjective x
  change glue _ (window _ _ (glue rfl u v)) (window _ _ (glue rfl u v)) = glue rfl u v
  rw [head_glue,tail_glue]

@[expose] def layout (e : l+m=n) : Word n ≃ Word l × Word m where
  toFun x := (window l 0 x,window m l x)
  invFun z := glue e z.1 z.2
  left_inv := uncut e
  right_inv z := Prod.ext (head_glue e z.1 z.2) (tail_glue e z.1 z.2)

theorem split_avg (e : l+m=n) (f : Word n → ℝ) :
    avg f = avg fun x => avg fun y => f (glue e x y) := by
  rw [← Avg.reindex (layout e).symm f,Avg.product]
  rfl

end PolylogExtractors.Matched

end

/-! ## The loss from deleting a specified number of bits -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
variable {q n m l j : ℕ}

variable {X Y Z : Type} [Fintype X] [Fintype Z] {μ : X → ℝ}

theorem omit_bits (hμ : Source μ n) {f : X → Y} {g : X → Z}
    (hg : Function.Injective (fun x => (f x,g x))) (h : Fintype.card Z ≤ 2^l)
    (he : m+l ≤ n) (z : Y) : marginalLaw μ f z ≤ 1/(2:ℝ)^m := by
  let s := univ.filter (fun x => f x = z)
  have h₁ : s.card ≤ Fintype.card Z := by
    rw [← card_univ]
    apply card_le_card_of_injOn g (fun _ _ => mem_univ _)
    intro x hx y hy t
    exact hg (Prod.ext (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) t)
  rw [marginalLaw,← sum_filter]
  have hm := sum_le_sum (s := s) fun x _ => hμ.2.2 x
  refine hm.trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hh : (s.card:ℝ) ≤ 2^l := by exact_mod_cast h₁.trans h
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [← pow_add,add_comm]
  exact pow_le_pow_right₀ one_le_two he

end PolylogExtractors.Matched

end

/-! ## Injective changes of the labels preserve the atom cap -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
variable {q n m l j : ℕ}

variable {X Y Z : Type} [Fintype X]

theorem capped {μ : X → ℝ} {f : X → Y} {g : X → Z}
    (h : ∀ z, marginalLaw μ f z ≤ 1/(2:ℝ)^m)
    (hg : ∀ x y, g x = g y ↔ f x = f y) :
    ∀ z, marginalLaw μ g z ≤ 1/(2:ℝ)^m := by
  intro z
  by_cases hz : ∃ x, g x = z
  · obtain ⟨x,rfl⟩ := hz
    simpa only [marginalLaw,hg] using h (f x)
  · push Not at hz
    simp only [marginalLaw,ite_eq_right (hz _),sum_const_zero]
    positivity

theorem inj_label {μ : X → ℝ} {f : X → Y} (h : ∀ z, marginalLaw μ f z ≤ 1/(2:ℝ)^m)
    {w : Y → Z} (hw : Function.Injective w) :
    ∀ z, marginalLaw μ (fun x => w (f x)) z ≤ 1/(2:ℝ)^m :=
  capped h (fun _ _ => hw.eq_iff)

end PolylogExtractors.Matched

end

/-! ## Min-entropy in the matched coordinates -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

variable {u v b d : ℕ} {μ : Word n → ℝ}

theorem first_cap (h : m ≤ n) (hμ : Source μ u) (he : v+(n-m) ≤ u) :
    ∀ z, marginalLaw μ (window m 0) z ≤ 1/(2:ℝ)^v :=
  omit_bits hμ (g := window (n-m) m) (layout (Nat.add_sub_of_le h)).injective
    (TV.card _).le he

theorem after_cap (e : d+m=n) (h : b ≤ m) (hμ : Source μ u) (he : v+(n-b) ≤ u) :
    ∀ z, marginalLaw μ (fun x => window b 0 (window m d x)) z ≤ 1/(2:ℝ)^v := by
  let G (x : Word n) := (window d 0 x,window (m-b) b (window m d x))
  refine omit_bits hμ (g := G) ?_ ?_ he
  · intro x y z
    have hg : G x = G y := congrArg Prod.snd z
    have ha := congrArg Prod.fst hg
    have hb := congrArg Prod.fst z
    have hc := congrArg Prod.snd hg
    apply (layout e).injective
    refine Prod.ext ha ?_
    apply (layout (Nat.add_sub_of_le h)).injective
    exact Prod.ext hb hc
  · rw [Fintype.card_prod,TV.card,TV.card,← pow_add,show d+(m-b) = n-b by omega]

theorem ends_cap (e : d+m=n) (h : b+b ≤ m) (hμ : Source μ u) (he : v+(n-(b+b)) ≤ u) :
    ∀ z, marginalLaw μ (fun x => ends b (window m d x)) z ≤ 1/(2:ℝ)^v := by
  have goal := inj_label (after_cap e h hμ he) (layout (l := b) (m := b) rfl).injective
  change ∀ z, marginalLaw μ (fun x => (window b 0 (window (b+b) 0 (window m d x)),
    window b b (window (b+b) 0 (window m d x)))) z ≤ _ at goal
  simpa only [MultiShift.low_window (by omega : 0+b ≤ b+b),
    MultiShift.low_window (le_refl (b+b)),ends] using goal

end PolylogExtractors.Matched

end

/-! ## The surplus estimate with an integral error budget -/

section

open Classical Finset

namespace PolylogExtractors.Fresh
variable {n m l u d h k ρ : ℕ}

open Lift
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem correlation {v : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {a : X → Word m} {b : Y → Word m}
    {Z : X → Y → ℝ} (hL : 1 ≤ l) (hd : 1 ≤ d)
    (room : m+4096*d^2*(1000*l) ≤ u+v)
    (hμ : Source μ 0) (hν : Source ν 0)
    (ha : ∀ z, marginalLaw μ a z ≤ 1/(2:ℝ)^u)
    (hb : ∀ z, marginalLaw ν b z ≤ 1/(2:ℝ)^v)
    (hz : Profile Z (1000*l) d) :
    |∑ x, ∑ y, μ x * ν y * Z x y * phase (a x) (b y)| ≤ 1/(2:ℝ)^(10*l) := by
  obtain ⟨B,hr,he⟩ := hz.2 _ le_rfl μ ν hμ hν
  have hk : 256 ≤ (↑(1000*l : ℕ):ℝ) := by exact_mod_cast (show 256 ≤ 1000*l by omega)
  have rank : (B.rank:ℝ) ≤ (2:ℝ)^((d:ℝ)*↑(1000*l : ℕ)) := by
    rw [← Nat.cast_mul,Real.rpow_natCast]
    exact_mod_cast hr
  have mass : (∑ x, ∑ y, if B x y = (Z x y : ℂ) then 0 else μ x * ν y) ≤
      1/(2:ℝ)^((↑(1000*l : ℕ)):ℝ) := by
    rw [Real.rpow_natCast]
    simpa only [mul_sum,mul_ite,mul_one,mul_zero] using he
  have val := surplus_general (u := u) (v := v) hk
    (show (1:ℝ) ≤ d by exact_mod_cast hd)
    (by exact_mod_cast room) hμ hν (by simpa only [Real.rpow_natCast] using ha)
    (by simpa only [Real.rpow_natCast] using hb) hz.1 rank mass
  rw [show (↑(1000*l : ℕ):ℝ)/100 = ↑(10*l : ℕ) by push_cast;ring,
    Real.rpow_natCast] at val
  exact val

end PolylogExtractors.Fresh

end

/-! ## A product test from a subset of observed levels -/

section

open Classical Finset

namespace PolylogExtractors.Fresh
variable {n m l u d h k ρ : ℕ}

variable {I : Type}

theorem subset {P : ℕ} (s : Finset I) (g : I → Word n → Word n → Prop)
    (A : ∀ i, LevelTest (fun x y => sign (g i x y)) ρ P)
    (hP : 4 ≤ P) (hs : s.card ≤ k) :
    ProductTest (fun x y => ∏ i ∈ s, sign (g i x y)) ρ P k := by
  let f := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s,by rwa [Fintype.card_coe],
    fun i x y => sign (g (f i).val x y),fun i => ⟨P,hP,le_rfl,A _⟩,?_⟩
  intro x y
  exact (s.prod_attach (fun i => sign (g i x y))).symm.trans
    (f.prod_comp (fun i => sign (g i.val x y))).symm

end PolylogExtractors.Fresh

end

/-! ## A surplus estimate for a simultaneous observation class -/

section

open Classical Finset

namespace PolylogExtractors.Fresh
variable {n m l u d h k ρ : ℕ}
variable {v : ℕ} {μ ν : Word n → ℝ} {a b : Word n → Word m}
  {left right : Word n → ℝ} {I : Type} [Fintype I]

theorem observe (hL : 1 ≤ l)
    (room : m+4096*(196*(ρ+1))^2*(1000*l) ≤ u+v)
    (hμ : Source μ 0) (hν : Source ν 0)
    (ha : ∀ z, marginalLaw μ a z ≤ 1/(2:ℝ)^u)
    (hb : ∀ z, marginalLaw ν b z ≤ 1/(2:ℝ)^v)
    (h₁ : Weight left) (h₂ : Weight right)
    (g : I → Word n → Word n → Prop)
    (hg : ∀ i, LevelTest (fun x y => sign (g i x y)) ρ h)
    (hh : 4 ≤ h) (hi : Fintype.card I * h ≤ 1000*l) :
    |∑ x, ∑ y, μ x * ν y * phase (a x) (b y) * (left x * right y) *
      ∏ i, bit (g i x y)| ≤ 1/(2:ℝ)^(10*l) := by
  refine tests univ g (fun x y => μ x * ν y * phase (a x) (b y) * (left x * right y)) ?_
  intro s _
  have ht := subset s g hg hh (show s.card ≤ Fintype.card I from card_le_univ _)
  have he := correlation hL (by omega) room hμ hν ha hb
    ((ht.profile (by omega) hi).weights h₁ h₂)
  refine le_trans (le_of_eq ?_) he
  apply congrArg abs
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ac_rfl

end PolylogExtractors.Fresh

end

/-! ## The linear factors left after fixing two Fourier characters -/

section

open Classical Finset

namespace PolylogExtractors.Fresh
variable {n m l u d h k ρ : ℕ}

/-- A nonzero frequency in the constant coordinate leaves a pairing
of uniform quality, allowing separate phases and separate labels. -/
@[expose] def Paired (μ ν : Word n → ℝ) (Q B : Word n → Word n → Word l) (ρ : ℕ) :=
  ∀ r : Word l, r ≠ 0 → ∀ s : Word l, ∃ (m u v : ℕ)
    (a b : Word n → Word m) (f g : Word n → ℝ),
    m+4096*(196*(ρ+1))^2*(1000*l) ≤ u+v ∧
    (∀ z, marginalLaw μ a z ≤ 1/(2:ℝ)^u) ∧
    (∀ z, marginalLaw ν b z ≤ 1/(2:ℝ)^v) ∧
    Weight f ∧ Weight g ∧
    ∀ x y, phase r (Q x y) * phase s (B x y) = phase (a x) (b y) * (f x * g y)

/-- The tests can depend on the two prescribed values. -/
@[expose] def Separated (ρ l : ℕ) (F : Word n → Word n → ℝ) :=
  ∃ (k h : ℕ) (left right : Word n → ℝ) (g : Fin k → Word n → Word n → Prop),
    Weight left ∧ Weight right ∧
    (∀ i, LevelTest (fun x y => sign (g i x y)) ρ h) ∧
    4 ≤ h ∧ k*h ≤ 1000*l ∧ ∀ x y, F x y = left x * right y * ∏ i, bit (g i x y)

theorem times {f g : Word n → ℝ} (hf : Weight f) (hg : Weight g) :
    Weight (fun x => f x * g x) := by
  intro x
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf x)).trans (hg x)

end PolylogExtractors.Fresh

end

/-! ## Restriction of every observation value to two support labels -/

section

open Classical Finset

namespace PolylogExtractors.Highest
variable {n k l m u ρ : ℕ}

theorem retained {X Y I J : Type} [Finite Y] [Finite J]
    {A : X → Y → Word u} (h : Observed A ρ)
    (f : I → X) (g : J → Y) : Observed (fun i j => A (f i) (g j)) ρ := by
  intro z
  refine ⟨fun i j => (h z).1 (f i) (g j),?_⟩
  obtain ⟨Ω,t,p,M,hp,hs,hM,hbad⟩ := (h z).2
  refine ⟨Ω,t,p,fun i => (M i).submatrix f g,hp,hs,?_,?_⟩
  · intro i
    exact ((M i).rank_submatrix_le f g).trans (hM i)
  · intro i j
    exact hbad (f i) (g j)

end PolylogExtractors.Highest

end
