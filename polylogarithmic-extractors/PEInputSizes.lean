module

public import PEHighestRestrict
import Mathlib.Analysis.SpecificLimits.Normed

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → bit

/-! # Products of support and observation indicators -/

section

open Classical Finset

namespace PolylogExtractors.Fresh
variable {n m l u d h k ρ : ℕ}

variable {I : Type} {A : Word n → Word n → Word u}

/-- Product of separate bounded weights restricted to one level of a permitted observation. -/
@[expose] def ClassTest (ρ u : ℕ) (F : Word n → Word n → ℝ) : Prop :=
  ∃ (a b : Word n → ℝ) (A : Word n → Word n → Word u) (z : Word u),
    Weight a ∧ Weight b ∧ Observed A ρ ∧
    ∀ x y, F x y = a x * b y * bit (A x y = z)

theorem ClassTest.bound {F : Word n → Word n → ℝ} (hf : ClassTest ρ u F) (x y) :
    |F x y| ≤ 1 := by
  obtain ⟨a,b,A,z,ha,hb,_,e⟩ := hf
  rw [e,abs_mul,abs_mul]
  refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (hb y)).trans (ha x))
  unfold bit
  split <;> simp

private theorem kept (s : Finset I) {f : Word n → ℝ}
    (hf : Weight f) (X : I → Word n → Word n) :
    Weight (fun x => ∏ i ∈ s, f (X i x)) := by
  intro x
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf _)

theorem ClassTest.product {F : Word n → Word n → ℝ} (hf : ClassTest ρ u F)
    (s : Finset I) (hs : s.card * (u+4) ≤ 1000*l)
    (X Y : I → Word n → Word n) {g : Word n → ℝ} (hg : Weight g) :
    Separated ρ l (fun x y => g y * ∏ i ∈ s, F (X i x) (Y i y)) := by
  obtain ⟨a,b,A,z,ha,hb,hA,e⟩ := hf
  let f := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s,u+4,_,_,fun i x y => A (X (f i).val x) (Y (f i).val y) = z,
    kept s ha X,times hg (kept s hb Y),fun i => Highest.retained hA _ _ z,by omega,
    by rwa [Fintype.card_coe],?_⟩
  intro x y
  let B (i : I) := bit (A (X i x) (Y i y) = z)
  have he := (s.prod_attach B).symm.trans (f.prod_comp (fun i => B i.val)).symm
  simp only [B] at he
  simp only [e,prod_mul_distrib,he]
  ac_rfl

end PolylogExtractors.Fresh

end

/-! ## Fixing a prefix leaves separate tests without conditioning -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
variable (p : MultiShift.Plan) {u ρ : ℕ}

theorem glue_add (e : l+m=n) (x x' : Word l) (y y' : Word m) :
    glue e x y + glue e x' y' = glue e (x+x') (y+y') := by
  rw [← uncut e (glue e x y + glue e x' y')]
  simp only [Window.add,head_glue,tail_glue]

theorem glue_cancel (e : l+m=n) (v : Word l) (u w : Word m) (y : Word n) :
    glue e v (u+window m l y+w)+y = glue e (v+window l 0 y) (u+w) := by
  conv_lhs => rhs; rw [← uncut e y]
  rw [glue_add,add_right_comm u,cancel]

/-- Evaluate a fixed second-input row at the concatenated word translated by `y`. -/
@[expose] def sumRow (e : p.d+m=n) (F : Word n → Word n → ℝ) (y : Word n)
    (z : Input p m) := F (glue e z.1 z.2+y) y

theorem sum_separated (e : p.d+m=n) {F : Word n → Word n → ℝ}
    (hf : Fresh.ClassTest ρ u F) {g : Word n → ℝ} (hg : Weight g)
    {I : Finset (Suffix p)} (hi : I.card * (u+4) ≤ 1000*p.L)
    (q : ℕ) (a : Word p.addr) (z : Word p.d) (v b : Word p.L) :
    Fresh.Separated ρ p.L (fun x y => if window p.d 0 y = z then g y *
      drawn p q I a (sumRow p e F y) (window m p.d x+window m p.d y) v b else 0) := by
  let h (y : Word n) := if window p.d 0 y = z then g y else 0
  have hh : Weight h := by
    intro y
    unfold h
    split
    · exact hg _
    · simp
  let X (i : Suffix p) (x : Word n) :=
    glue e (tag p q m a (p.decode v) (p.decode b) i + z) (window m p.d x + p.W m a i)
  refine Eq.mpr (congrArg (Fresh.Separated ρ p.L) ?_)
    (hf.product I hi X (fun _ => id) hh)
  funext x y
  by_cases hy : window p.d 0 y = z
  · simp only [hy,↓reduceIte,drawn,sumRow,sample,glue_cancel,h,X,id_eq]
  · simp only [hy,↓reduceIte,h,zero_mul]

end PolylogExtractors.Matched

end

/-! ## Joining complete blocks before their two remainders -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

/-- Length conditions allowing equal-length prefixes followed by the two suffixes. -/
structure Weave (a n b m : ℕ) : Prop where
  fst : b ≤ a
  snd : b ≤ n
  size : a+n=m

variable {a b : ℕ} (h : Weave a n b m)

include h in
theorem Weave.fit : b+b+((a-b)+(n-b)) = m := by
  have := h.fst
  have := h.snd
  have := h.size
  omega

/-- Concatenate the two `b`-bit prefixes followed by the two suffixes in order. -/
@[expose] def weave (x : Word a) (y : Word n) :=
  glue h.fit (glue rfl (window b 0 x) (window b 0 y))
    (glue rfl (window (a-b) b x) (window (n-b) b y))

/-- Recover the first word by joining its prefix and suffix across the second prefix. -/
@[expose] def first (c : Word m) :=
  glue (Nat.add_sub_of_le h.fst) (window b 0 (window (b+b) 0 c))
    (window (a-b) 0 (window ((a-b)+(n-b)) (b+b) c))

/-- Recover the second word from its prefix and the final suffix. -/
@[expose] def second (c : Word m) :=
  glue (Nat.add_sub_of_le h.snd) (window b b (window (b+b) 0 c))
    (window (n-b) (a-b) (window ((a-b)+(n-b)) (b+b) c))

theorem first_weave (x : Word a) (y : Word n) : first h (weave h x y) = x := by
  simp only [weave,first,head_glue,tail_glue,uncut]

theorem second_weave (x : Word a) (y : Word n) : second h (weave h x y) = y := by
  simp only [weave,second,head_glue,tail_glue,uncut]

theorem weave_split (c : Word m) : weave h (first h c) (second h c) = c := by
  simp only [weave,first,second,head_glue,tail_glue,uncut]

/-- Reversible encoding of two words that places both prefixes first. -/
@[expose] def cloth : Word a × Word n ≃ Word m where
  toFun z := weave h z.1 z.2
  invFun c := (first h c,second h c)
  left_inv _ := Prod.ext (first_weave h _ _) (second_weave h _ _)
  right_inv := weave_split h

theorem end_weave (x : Word a) (y : Word n) :
    ends b (weave h x y) = (window b 0 x,window b 0 y) := by
  rw [ends,← Readout.Stream.in_prefix (by omega : 0+b ≤ b+b) (weave h x y),
    ← Readout.Stream.in_prefix (le_refl (b+b)) (weave h x y)]
  simp only [weave,head_glue,tail_glue]

theorem first_add (c w : Word m) : first h (c+w) = first h c + first h w := by
  simp only [first,Window.add,glue_add]

theorem second_add (c w : Word m) : second h (c+w) = second h c + second h w := by
  simp only [second,Window.add,glue_add]

end PolylogExtractors.Matched

end

/-! ## Every nonzero output character pairs all complete blocks -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
variable {E : Type} [Field E] [Algebra 𝔽 E] (e : E ≃ₗ[𝔽] Word l)

/-- Apply output parity `r` to the field pairing with fixed word `x`. -/
@[expose] def functional (r : Word l) (x : Word (q*l)) : Module.Dual 𝔽 (Word (q*l)) where
  toFun y := Flat.linear r (e (pair e y x))
  map_add' y z := by rw [pair_add,map_add,map_add]
  map_smul' c y := by
    rcases (show ∀ a : 𝔽, a = 0 ∨ a = 1 by decide) c with rfl|rfl
    · simp [pair]
    · simp

/-- Binary coefficients representing the parity of the field pairing against `x`. -/
@[expose] def dual (r : Word l) (x : Word (q*l)) :=
  Flat.coords (functional e r x)

theorem phase_pair (r : Word l) (x y : Word (q*l)) :
    phase r (e (pair e x y)) = phase x (dual e r y) := by
  rw [Fourier.swap r]
  change sign (Flat.linear r (e (pair e x y)) = 0) =
    sign (Flat.linear (Flat.coords (functional e r y)) x = 0)
  rw [Flat.linear_coords]
  rfl

theorem onto (x : Word (q*l)) (hx : x ≠ 0) :
    Function.Surjective (fun y => pair e y x) := by
  have h : ∃ i, view e q x i ≠ 0 := by
    by_contra! h
    exact hx ((view e q).injective (by rw [map_zero]; exact funext h))
  obtain ⟨i,hi⟩ := h
  intro z
  refine ⟨(view e q).symm (Pi.single i (z/view e q x i)),?_⟩
  simp only [pair,LinearEquiv.apply_symm_apply]
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same,div_mul_cancel₀ _ hi]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_mul]
  · simp

end PolylogExtractors.Matched

end

/-! ## The label transformation loses no entropy -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
variable {E : Type} [Field E] [Algebra 𝔽 E] (e : E ≃ₗ[𝔽] Word l)

theorem dual_inj {r : Word l} (hr : r ≠ 0) :
    Function.Injective (dual (q := q) e r) := by
  intro x y h
  by_contra hne
  have hn : x+y ≠ 0 := by
    intro z
    exact hne ((eq_neg_of_add_eq_zero_left z).trans (by
      funext i
      exact ZMod.neg_eq_self_mod_two _))
  have zero (w : Word l) : Flat.linear r w = 0 := by
    obtain ⟨v,rfl⟩ := e.surjective w
    obtain ⟨t,rfl⟩ := onto e (x+y) hn v
    have ht := congrArg (fun u => Flat.linear u t) h
    change Flat.linear (Flat.coords (functional e r x)) t =
      Flat.linear (Flat.coords (functional e r y)) t at ht
    rw [Flat.linear_coords,Flat.linear_coords] at ht
    change Flat.linear r (e (pair e t x)) = Flat.linear r (e (pair e t y)) at ht
    change Flat.linear r (e (pair e t (x+y))) = 0
    rw [pair_swap,pair_add,map_add,map_add,pair_swap e x,pair_swap e y,ht]
    exact (show ∀ z : 𝔽, z+z=0 by decide) _
  apply hr
  rw [← Flat.coords_linear r]
  exact funext fun i => zero _

end PolylogExtractors.Matched

end

/-! ## Character of the polar form on both halves -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

/-- Concatenate both equal-length components into a single word. -/
@[expose] def join (z : WordPair m) := Fin.append z.1 z.2

theorem join_inj : Function.Injective (join (m := m)) := (Fin.appendEquiv m m).injective

variable {E : Type} [Field E] [Algebra 𝔽 E] (e : E ≃ₗ[𝔽] Word l)

/-- Concatenate the two pairing functionals’ coefficient vectors in reverse order. -/
@[expose] def twisted (r : Word l) (z : WordPair (q*l)) :=
  Fin.append (dual e r z.2) (dual e r z.1)

theorem twisted_inj {r : Word l} (hr : r ≠ 0) :
    Function.Injective (twisted (q := q) e r) := by
  intro x y h
  have w : (dual e r x.2,dual e r x.1) = (dual e r y.2,dual e r y.1) :=
    join_inj h
  exact Prod.ext (dual_inj e hr (congrArg Prod.snd w)) (dual_inj e hr (congrArg Prod.fst w))

theorem polar_phase (r : Word l) (x y : WordPair (q*l)) :
    phase r (e (polar e x y)) = phase (join x) (twisted e r y) := by
  rw [polar,map_add,Fourier.sum_input,phase_pair,phase_pair,join,twisted,phase_append]

end PolylogExtractors.Matched

end

/-! ## Uniformizing the constant value on sum inputs -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
variable {E : Type} [Field E] [Algebra 𝔽 E] (e : E ≃ₗ[𝔽] Word l)
variable {μ ν : Word n → ℝ} {ρ u v : ℕ}

theorem summed {X Y : Word n → WordPair (q*l)} (Z : WordPair (q*l))
    (hu : ∀ z, marginalLaw μ X z ≤ 1/(2:ℝ)^u)
    (hv : ∀ z, marginalLaw ν Y z ≤ 1/(2:ℝ)^v)
    (room : q*l+q*l+4096*(196*(ρ+1))^2*(1000*l) ≤ u+v) :
    Fresh.Paired μ ν (fun x y => e (form e (X x+Y y)))
      (fun x y => e (polar e (X x+Y y) Z)) ρ := by
  intro r hr s
  let f (z : WordPair (q*l)) := phase r (e (form e z)) * phase s (e (polar e z Z))
  have hf (z : WordPair (q*l)) : |f z| ≤ 1 := by
    simp only [f,abs_mul,Fourier.abs_phase,mul_one,le_refl]
  refine ⟨q*l+q*l,u,v,fun x => join (X x),fun y => twisted e r (Y y),
    fun x => f (X x),fun y => f (Y y),room,
    inj_label hu join_inj,inj_label hv (twisted_inj e hr),fun _ => hf _,fun _ => hf _,?_⟩
  intro x y
  simp only [f,form_add,polar_add,map_add,Fourier.sum_input,polar_phase e r]
  ac_rfl

end PolylogExtractors.Matched

end

/-! ## Uniformizing the constant value on pair inputs -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
variable {E : Type} [Field E] [Algebra 𝔽 E] (e : E ≃ₗ[𝔽] Word l)
variable {μ ν : Word n → ℝ} {ρ u v : ℕ}

theorem paired {X Y : Word n → Word (q*l)} (Z : WordPair (q*l))
    (hu : ∀ z, marginalLaw μ X z ≤ 1/(2:ℝ)^u)
    (hv : ∀ z, marginalLaw ν Y z ≤ 1/(2:ℝ)^v)
    (room : q*l+4096*(196*(ρ+1))^2*(1000*l) ≤ u+v) :
    Fresh.Paired μ ν (fun x y => e (form e (X x,Y y)))
      (fun x y => e (polar e (X x,Y y) Z)) ρ := by
  intro r hr s
  refine ⟨q*l,u,v,X,fun y => dual e r (Y y),
    fun x => phase s (e (pair e (X x) Z.2)),fun y => phase s (e (pair e (Y y) Z.1)),
    room,hu,inj_label hv (dual_inj e hr),fun _ => (Fourier.abs_phase _ _).le,
    fun _ => (Fourier.abs_phase _ _).le,?_⟩
  intro x y
  simp only [form,polar,map_add,Fourier.sum_input,phase_pair]

end PolylogExtractors.Matched

end

/-! ## Admissible instances for arbitrary absolute exponents -/

section

open Classical

namespace PolylogExtractors.Examples

open Filter

/-- A size in the useful range with any prescribed slack. The entropy
    is one modulo sixteen for the extra-bit branch of the list construction. -/
theorem sizes (C D N : ℕ) :
    ∃ n k : ℕ, 16 ≤ k ∧ k % 16 = 1 ∧ k + N ≤ n ∧ (scale n + D)^C ≤ k := by
  have a := tendsto_pow_const_div_const_pow_of_one_lt C (r := 2) (by norm_num)
  obtain ⟨m,hg,hr⟩ := ((eventually_ge_atTop (27+D+N)).and
    (a.eventually (gt_mem_nhds (show (0:ℝ) < 1/2^C by positivity)))).exists
  have e : (2*m)^C ≤ 2^m := by
    have t : ((m:ℝ)^C * 2^C) < 1 * 2^m :=
      (div_lt_div_iff₀ (by positivity : (0:ℝ) < 2^m)
        (by positivity : (0:ℝ) < 2^C)).mp hr
    rw [one_mul,mul_comm,← mul_pow] at t
    exact_mod_cast t.le
  have a : m < 2^m := Nat.lt_two_pow_self
  refine ⟨2^(m+6),16*2^m+1,by omega,by omega,?_,?_⟩
  · rw [pow_add]
    omega
  · have b : Nat.clog 2 (2 * 2^(m+6)) ≤ m+7 :=
      Nat.clog_le_of_le_pow (by rw [pow_succ' 2 (m+6)])
    exact (Nat.pow_le_pow_left (show scale (2^(m+6)) + D ≤ 2*m by
      unfold scale; omega) C).trans (by omega)

/-- Both atom caps hold for the same pair of independent uniform words. -/
theorem uniform {n k : ℕ} (h : k ≤ n) : Source (fair n) k := by
  refine ⟨fun x => by unfold fair; positivity,Net.Board.fair_sum n,fun x => ?_⟩
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

end PolylogExtractors.Examples

end
