module

public import PEFreshHalf
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → bit

/-! # Union bounds for distinct projected offsets -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

open Fresh

variable {X I Y : Type} [Fintype X] {ε : ℝ}

theorem union_le (s : Finset I) (g : X → Prop) (f : I → X → Prop)
    (bad : ∀ x, g x → ∃ i ∈ s, f i x)
    (tail : ∀ i ∈ s, avg (fun x => bit (f i x)) ≤ ε) :
    avg (fun x => bit (g x)) ≤ s.card * ε := by
  have hb (x : X) : bit (g x) ≤ ∑ i ∈ s, bit (f i x) := by
    have hn (i : I) (_ : i ∈ s) : 0 ≤ bit (f i x) := by unfold bit; split <;> simp
    by_cases h : g x
    · obtain ⟨i,hi,hf⟩ := bad x h
      exact le_trans (by simp [bit,h,hf] : bit (g x) ≤ bit (f i x))
        (single_le_sum hn hi)
    · simpa only [bit,h,↓reduceIte] using sum_nonneg hn
  refine (Avg.mono hb).trans ?_
  rw [Avg.sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum tail

theorem inj_cost (s : Finset I) (f : X → I → Y)
    (he : 0 ≤ ε) (tail : ∀ i ∈ s, ∀ k ∈ s, i ≠ k →
      avg (fun x => if f x i = f x k then (1:ℝ) else 0) ≤ ε) :
    avg (fun x => bit (¬Set.InjOn (f x) s)) ≤ (s.card:ℝ)^2 * ε := by
  have e : ((s ×ˢ s).card : ℝ) = s.card ^ 2 := by rw [card_product,Nat.cast_mul,sq]
  rw [← e]
  refine union_le _ _ (fun z x => z.1 ≠ z.2 ∧ f x z.1 = f x z.2) ?_ ?_
  · intro x hx
    by_contra ht
    exact hx fun _ hi _ hk eq => by
      by_contra hn
      exact ht ⟨(_,_),mem_product.mpr ⟨hi,hk⟩,hn,eq⟩
  · rintro ⟨i,k⟩ h
    obtain ⟨hi,hk⟩ := mem_product.mp h
    by_cases ht : i = k
    · simpa only [bit,ht,ne_eq,not_true_eq_false,false_and,↓reduceIte,Avg.czero] using he
    · simpa only [bit,ne_eq,ht,not_false_eq_true,true_and] using tail i hi k hk ht

end PolylogExtractors.Matched

end

/-! ## Binary linearity and surjectivity of the padded projection -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable (p : Plan) (m : ℕ)

theorem scaled_apply (u : K p.J) (x : Word (p.padded m)) (j : Fin (p.chunks m)) :
    Strip.unpack (p.scaled m u x) j = p.encode (u * p.decode (Strip.unpack x j)) := by
  unfold scaled
  erw [Strip.read]

theorem by_blocks {x y : Word (p.padded m)}
    (h : ∀ j : Fin (p.chunks m), Strip.unpack x j = Strip.unpack y j) : x = y := by
  funext k
  obtain ⟨⟨j,t⟩,rfl⟩ := (finProdFinEquiv (m := p.chunks m) (n := p.L)).surjective k
  exact congrFun (h j) t

theorem scaled_mul (u v : K p.J) (x : Word (p.padded m)) :
    p.scaled m u (p.scaled m v x) = p.scaled m (u*v) x := by
  apply p.by_blocks
  intro j
  simp only [scaled_apply, encode, decode, LinearEquiv.symm_apply_apply, mul_assoc]

theorem scaled_one (x : Word (p.padded m)) : p.scaled m 1 x = x := by
  apply p.by_blocks
  intro j
  rw [p.scaled_apply, one_mul]
  exact LinearEquiv.apply_symm_apply _ _

theorem proj_onto {u : K p.J} (hu : u ≠ 0) : Function.Surjective (p.proj m u) := by
  intro x
  obtain ⟨y,hy⟩ := Window.onto (p.padded_bounds m).1 x
  refine ⟨p.scaled m u⁻¹ y, ?_⟩
  rw [proj, p.scaled_mul, mul_inv_cancel₀ hu, p.scaled_one, hy]

theorem proj_sum (u : K p.J) (x y : Word (p.padded m)) :
    p.proj m u (x+y) = p.proj m u x + p.proj m u y := by
  have e : p.scaled m u (x+y) = p.scaled m u x + p.scaled m u y := by
    apply p.by_blocks
    intro j
    change _ = Strip.unpack (p.scaled m u x) j + Strip.unpack (p.scaled m u y) j
    rw [p.scaled_apply, p.scaled_apply, p.scaled_apply]
    change p.encode (u * p.decode (Strip.unpack x j + Strip.unpack y j)) = _
    rw [map_add, mul_add, map_add]
  rw [proj, e, Window.add]
  rfl

theorem proj_add (u v : K p.J) (x : Word (p.padded m)) :
    p.proj m (u+v) x = p.proj m u x + p.proj m v x := by
  have e : p.scaled m (u+v) x = p.scaled m u x + p.scaled m v x := by
    apply p.by_blocks
    intro j
    change _ = Strip.unpack (p.scaled m u x) j + Strip.unpack (p.scaled m v x) j
    rw [p.scaled_apply, p.scaled_apply, p.scaled_apply, add_mul, map_add]
  rw [proj, e, Window.add]
  rfl

end Plan

end PolylogExtractors.MultiShift

end

/-! ## Centered averages of translated tests -/

section

namespace PolylogExtractors.MultiShift
open Shear Finset

variable {S : Type} [Fintype S] [Nonempty S] {m : ℕ}

/-- Average of `f` over shifts from `x` minus its uniform mean. -/
@[expose] def drift (X : S → Word m) (f : Word m → ℝ) (x : Word m) :=
  avg (fun s => f (x+X s)) - avg f

theorem translate (f : Word m → ℝ) (y : Word m) :
    avg (fun x => f (x+y)) = avg f :=
  Avg.reindex (Equiv.addRight _) f

theorem drift_zero (X : S → Word m) (f : Word m → ℝ) :
    avg (drift X f) = 0 := by
  unfold drift
  rw [Avg.sub, Avg.interchange]
  simp only [translate, Avg.const, sub_self]

theorem drift_abs (X : S → Word m) {f : Word m → ℝ} (hf : Weight f) (x : Word m) :
    |drift X f x| ≤ 2 := by
  unfold drift
  refine (abs_sub _ _).trans ?_
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  exact add_le_add ((Avg.abs_le _).trans (Avg.le fun s => hf _))
    ((Avg.abs_le _).trans (Avg.le hf))

theorem translated_bias (x a : Word m) (f : Word m → ℝ) :
    bias (fun y => f (y+x)) a = bias f a * phase a x := by
  rw [bias, bias, sum_mul, ← Equiv.sum_comp (Equiv.addRight x)]
  refine sum_congr rfl fun y _ => ?_
  change f (y+x+x) * phase a (y+x) = _
  rw [add_assoc, ZModModule.add_self, add_zero, Fourier.sum_input, mul_assoc]

theorem drift_bias (X : S → Word m) (f : Word m → ℝ) (a : Word m) :
    bias (drift X f) a = if a = 0 then 0 else
      bias f a * avg (fun s => phase a (X s)) := by
  by_cases ha : a = 0
  · subst a
    have h := drift_zero X f
    rw [avg, div_eq_zero_iff] at h
    simp only [bias, phase, Pi.zero_apply, zero_mul, sum_const_zero, sign, ite_true, mul_one]
    exact h.resolve_right (by exact_mod_cast Fintype.card_ne_zero)
  rw [ite_eq_right ha, bias]
  simp only [drift, sub_mul, sum_sub_distrib, ← mul_sum, uniform_orth ha, mul_zero, sub_zero]
  simp only [← Avg.mulc]
  rw [← Avg.sum, ← Avg.cmul]
  exact Avg.cong fun s => translated_bias _ _ _

end PolylogExtractors.MultiShift

end

/-! ## A second moment estimate for a family of convolutions -/

section

namespace PolylogExtractors.MultiShift
open Shear Finset

variable {R S : Type} [Fintype R] [Nonempty R] [Fintype S] [Nonempty S]
  {m : ℕ} {δ : ℝ}

omit [Nonempty R] in
/-- A squared Fourier bound averaged over the common parameter suffices. -/
theorem drift_square (X : R → S → Word m)
    (hX : ∀ a : Word m, a ≠ 0 → avg (fun r => avg (fun s => phase a (X r s)) ^ 2) ≤ δ ^ 2)
    {f : Word m → ℝ} (hf : Weight f) :
    avg (fun r => avg fun x => drift (X r) f x ^ 2) ≤ δ ^ 2 := by
  have h : avg (fun r => ∑ a, bias (drift (X r) f) a ^ 2) ≤
      (∑ a, bias f a ^ 2) * δ ^ 2 := by
    rw [Avg.sum, sum_mul]
    refine sum_le_sum fun a _ => ?_
    by_cases ha : a = 0
    · simp only [drift_bias, ha, ite_true, zero_pow (by decide : 2 ≠ 0), Avg.czero]
      positivity
    simp only [drift_bias, ite_eq_right ha, mul_pow, Avg.cmul]
    exact mul_le_mul_of_nonneg_left (hX a ha) (sq_nonneg _)
  simp only [parseval, Avg.cmul, mul_assoc] at h
  have ht := (mul_le_mul_iff_right₀ (show 0 < (2:ℝ)^m by positivity)).mp h
  change avg (fun r => (∑ x, drift (X r) f x ^ 2) / (Fintype.card (Word m) : ℝ)) ≤ _
  rw [Avg.div]
  refine (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)).trans ?_
  rw [mul_div_right_comm]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  exact Avg.le (f := fun x => f x ^ 2) fun x => by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2

theorem drift_abs_avg (X : R → S → Word m)
    (hX : ∀ a : Word m, a ≠ 0 → avg (fun r => avg (fun s => phase a (X r s)) ^ 2) ≤ δ ^ 2)
    (hd : 0 ≤ δ) {f : Word m → ℝ} (hf : Weight f) :
    avg (fun r => avg fun x => |drift (X r) f x|) ≤ δ := by
  apply le_of_sq_le_sq _ hd
  refine (Avg.square _).trans ((Avg.mono fun r => Avg.square _).trans ?_)
  simp only [sq_abs]
  exact drift_square X hX hf

end PolylogExtractors.MultiShift

end

/-! ## Product comparisons and their centered terms -/

section

namespace PolylogExtractors.MultiShift
open Finset

variable {Ω ι : Type} [Fintype Ω] [Nonempty Ω] {m l : ℕ}
  {ε δ : ℝ} {S : Finset ι} {X : Ω → ι → Word m}

/-- Comparison with independent uniform samples for all bounded separate tests. -/
@[expose] def Good (S : Finset ι) (X : Ω → ι → Word m) (ε : ℝ) : Prop :=
  ∀ f : ι → Word m → ℝ, (∀ i, Weight (f i)) →
    |avg (fun x => ∏ i ∈ S, f i (X x i)) - ∏ i ∈ S, avg (f i)| ≤ ε

omit [Nonempty Ω] in
theorem Good.weaken (h : Good S X ε) (he : ε ≤ δ) : Good S X δ :=
  fun f hf => (h f hf).trans he

theorem abs_mean {f : Ω → ℝ} (hf : Weight f) : |avg f| ≤ 1 :=
  (Avg.abs_le _).trans (Avg.le hf)

theorem abs_means (S : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i, Weight (f i)) :
    |∏ i ∈ S, avg (f i)| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => abs_mean (hf i)

omit [Nonempty Ω] in
theorem centered_product (hS : S.Nonempty) (hd : 0 ≤ δ)
    (h : ∀ U ⊆ S, U.card ≤ l → Good U X ε)
    {r : ι → Word m → ℝ} (hr : ∀ i, Weight (r i))
    (hz : ∀ i, avg (r i) = 0) (ha : ∀ i, avg (fun x => |r i x|) ≤ δ) :
    |avg (fun x => ∏ i ∈ S, r i (X x i))| ≤ ε + δ^l := by
  by_cases hs : S.card ≤ l
  · obtain ⟨i, hi⟩ := hS
    have H := h S (Subset.refl _) hs r hr
    rw [prod_eq_zero hi (hz i), sub_zero] at H
    exact H.trans (le_add_of_nonneg_right (pow_nonneg hd _))
  obtain ⟨U,hU,hcard⟩ := exists_subset_card_eq (le_of_not_ge hs)
  have H := h U hU hcard.le (fun i x => |r i x|) fun i x => by
    rw [abs_abs]
    exact hr i x
  refine (Avg.abs_le _).trans ((Avg.mono (g := fun x => ∏ i ∈ U, |r i (X x i)|) ?_).trans ?_)
  · intro x
    rw [abs_prod]
    exact prod_le_prod_of_subset_of_le_one₀ hU (fun i _ => abs_nonneg _) fun i _ _ => hr i _
  have ht : (∏ i ∈ U, avg fun x => |r i x|) ≤ δ ^ l := by
    rw [← hcard, ← prod_const]
    exact prod_le_prod₀ (fun i _ => Avg.nonneg fun _ => abs_nonneg _) fun i _ => ha i
  exact (sub_le_iff_le_add.mp (le_trans (le_abs_self _) H)).trans (add_le_add_right ht _)

end PolylogExtractors.MultiShift

end

/-! ## Pulling back a character and averaging on a linear image -/

section

namespace PolylogExtractors.MultiShift
open Finset

variable {m n : ℕ}

/-- A nonzero character stays nonzero on pulling back by an additive surjection. -/
theorem pull_phase (E : Word n → Word m) (hE : Function.Surjective E)
    (hl : ∀ x y, E (x+y) = E x + E y) {a : Word m} (ha : a ≠ 0) :
    ∃ b : Word n, b ≠ 0 ∧ ∀ x, phase a (E x) = phase b x := by
  let u := (AddMonoidHom.mk' E hl).toZModLinearMap 2
  refine ⟨Flat.transpose u a, ?_, Flat.transpose_eval u a⟩
  intro he
  have hz : Flat.linear a = 0 := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hE y
    change Flat.linear a (u x) = 0
    have h : Flat.linear (Flat.transpose u a) = (Flat.linear a).comp u :=
      Flat.linear_coords ((Flat.linear a).comp u)
    rw [← LinearMap.comp_apply, ← h, he]
    simp [Flat.eval_linear]
  apply ha
  rw [← Flat.coords_linear a, hz]
  rfl

theorem phase_square {G : Type} [AddGroup G] [Fintype G]
    (f : G → Word m) (hf : ∀ x y, f (x+y) = f x + f y) (a : Word m) :
    avg (fun x => phase a (f x)) ^ 2 = avg (fun x => phase a (f x)) := by
  let g (x : G) := phase a (f x)
  have eq (x : G) : g x * avg g = avg g := by
    rw [← Avg.cmul]
    refine (Avg.cong ?_).trans (Avg.reindex (Equiv.addLeft x) g)
    intro y
    change phase a (f x) * phase a (f y) = phase a (f (x+y))
    rw [hf, Fourier.sum_input]
  change avg g ^ 2 = avg g
  rw [sq, ← Avg.mulc]
  simp only [eq, Avg.const]

theorem one_exception {X : Type} [Fintype X] [Nonempty X] (x : X) {δ : ℝ}
    (hd : 0 ≤ δ) {f : X → ℝ} (hx : f x ≤ 1) (hf : ∀ y, y ≠ x → f y ≤ δ) :
    avg f ≤ 1/(Fintype.card X:ℝ) + δ := by
  classical
  refine (Avg.mono (g := fun y => (if y = x then 1 else 0) + δ) ?_).trans_eq ?_
  · intro y
    split
    · subst y; exact hx.trans (le_add_of_nonneg_right hd)
    · rename_i h; simpa using hf y h
  · rw [Avg.add, Avg.const, avg]
    simp

end PolylogExtractors.MultiShift

end

/-! ## Fourier bias of a shift from a seed pair -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

theorem phase_shift {m : ℕ} (j : ℕ) (r : Word (deg j+deg j)) (a : Word m) :
    phase a (shift j m r) = Bit.phase (Bit.code j r a) := by
  let f := (AddMonoidHom.mk' (Bit.code (n := m) j r) (Bit.linear j r)).toZModLinearMap 2
  change sign (Flat.linear (Flat.coords f) a = 0) = sign (f a = 0)
  rw [Flat.linear_coords]

theorem shift_bias {m : ℕ} (j : ℕ) {a : Word m} (ha : a ≠ 0) :
    |avg (fun r => phase a (shift j m r))| ≤ (m:ℝ)/2^deg j := by
  simp only [phase_shift]
  rw [Bit.pair_avg]
  simp only [Bit.code, Fin.append_left, Fin.append_right,
    LinearEquiv.symm_apply_apply, Bit.scalar_mean]
  rw [avg, sum_boole, Tower.card, Nat.cast_pow, Nat.cast_ofNat, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Tower.roots ha j) (by positivity)

end PolylogExtractors.MultiShift

end

/-! ## The padded direction and the cost of a line average -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable {p : Plan} {m : ℕ}

theorem direction_bias (hm : m ≤ 2*p.n) (hL : p.L ≤ p.n)
    {a : Word (p.padded m)} (ha : a ≠ 0) :
    |avg (fun r => phase a (shift p.vIndex (p.padded m) r))| ≤ 1/2^(200*p.A) := by
  apply (shift_bias _ ha).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h0 : p.padded m ≤ 2^scale p.n := by
    have hm' := (p.padded_bounds m).2
    rw [scale, pow_add]
    have h := Nat.le_pow_clog (by decide : 1 < 2) (2*p.n)
    omega
  have h1 : p.padded m * 2^(200*p.A) ≤ 2^p.v := by
    apply (Nat.mul_le_mul_right _ h0).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := p.v_low; omega)
  exact_mod_cast h1

theorem line_square (hm : m ≤ 2*p.n) (hL : p.L ≤ p.n)
    {a : Word m} (ha : a ≠ 0) :
    avg (fun r => avg (fun u => phase a (p.proj m u (shift p.vIndex (p.padded m) r))) ^ 2) ≤
      1/2^p.L + 1/2^(200*p.A) := by
  have hs (r) := phase_square (fun u => p.proj m u (shift p.vIndex (p.padded m) r))
    (fun u v => p.proj_add m u v _) a
  simp only [hs]
  rw [Avg.interchange]
  have hc : (Fintype.card (K p.J) : ℝ) = 2^p.L := by
    rw [Tower.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hc]
  apply one_exception (0 : K p.J) (by positivity)
  · exact Avg.le fun _ => (le_abs_self _).trans (Fourier.abs_phase _ _).le
  intro u hu
  obtain ⟨b,hb,h⟩ := pull_phase _ (p.proj_onto m hu) (p.proj_sum m u) ha
  simp only [h]
  exact (le_abs_self _).trans (direction_bias hm hL hb)

end Plan

end PolylogExtractors.MultiShift

end

/-! # Replacing separate bounded averages one coordinate at a time -/

section

namespace PolylogExtractors.MultiShift
open Finset

variable {Ω ι X : Type}

theorem prod_replace (I : Finset ι) {f g : ι → ℝ} (hf : Weight f) (hg : Weight g) :
    |(∏ i ∈ I, f i) - ∏ i ∈ I, g i| ≤ ∑ i ∈ I, |f i - g i| := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have h : |∏ i ∈ I, f i| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf _)
    refine (abs_sub_le _ (g i * ∏ i ∈ I, f i) _).trans ?_
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) h)
      ((mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih)

variable [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X]

theorem avg_cost {δ : ℝ} {f g : Ω → ℝ} (h : ∀ x, |f x - g x| ≤ δ) :
    |avg f - avg g| ≤ δ := by
  rw [← Avg.sub]
  exact (Avg.abs_le _).trans (Avg.le h)

theorem mean_replace (I : Finset ι) {δ : ℝ} {f : Ω → X → ι → ℝ} {g : ι → ℝ}
    (hf : ∀ z x, Weight (f z x)) (hg : Weight g)
    (h : ∀ i, avg (fun z => avg fun x => |f z x i - g i|) ≤ δ) :
    |avg (fun z => avg fun x => ∏ i ∈ I, f z x i) - ∏ i ∈ I, g i| ≤ I.card * δ := by
  let e (z : Ω) (x : X) := (∏ i ∈ I, f z x i) - ∏ i ∈ I, g i
  have eq : avg (fun z => avg (e z)) =
      avg (fun z => avg fun x => ∏ i ∈ I, f z x i) - ∏ i ∈ I, g i := by
    simp only [e, Avg.sub, Avg.const]
  rw [← eq]
  refine (Avg.abs_le _).trans ?_
  have a (z) : |avg (e z)| ≤ avg (fun x => ∑ i ∈ I, |f z x i - g i|) :=
    (Avg.abs_le _).trans (Avg.mono fun x => prod_replace I (hf z x) hg)
  refine (Avg.mono a).trans ?_
  simp only [Avg.sum]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := I) fun i _ => h i

end PolylogExtractors.MultiShift

end

/-! ## The accumulated error of the line averages -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

theorem add_reciprocals {a b d : ℕ} (ha : d+1 ≤ a) (hb : d+1 ≤ b) :
    (1:ℝ)/2^a + 1/2^b ≤ 1/2^d := by
  refine (add_le_add (Vary.cheaper ha) (Vary.cheaper hb)).trans ?_
  rw [pow_succ, ← add_div]
  exact le_of_eq (by ring)

namespace Plan

variable {p : Plan} {m : ℕ} {ι : Type}

/-- Project the direction generated by `r` after multiplying each block by `u`. -/
@[expose] def beam (p : Plan) (m : ℕ) (r : Word (p.v+p.v)) (u : K p.J) : Word m :=
  p.proj m u (shift p.vIndex (p.padded m) r)

theorem line_cost (hp : p.Valid) (hm : m ≤ 2*p.n) (hL : p.L ≤ p.n)
    {I : Finset ι} (hc : I.card ≤ 2^p.t)
    {f : ι → Word m → ℝ} (hf : ∀ i, Weight (f i)) :
    |avg (fun r => avg fun c => ∏ i ∈ I, avg fun u => f i (c + p.beam m r u)) -
      ∏ i ∈ I, avg (f i)| ≤ 1/2^(50*p.A) := by
  have H (a : Word m) (ha : a ≠ 0) :
      avg (fun r => avg (fun u => phase a (p.beam m r u)) ^ 2) ≤ ((1:ℝ)/2^(90*p.A))^2 := by
    refine (line_square hm hL ha).trans ?_
    rw [div_pow, one_pow, ← pow_mul]
    have := hp.pos
    have := p.L_low
    exact add_reciprocals (by omega) (by omega)
  refine (mean_replace I (δ := 1/2^(90*p.A))
    (f := fun r c i => avg fun u => f i (c+p.beam m r u)) (g := fun i => avg (f i))
    (fun r c i => abs_mean fun _ => hf i _) (fun i => abs_mean (hf i))
    (fun i => drift_abs_avg (p.beam m) H (by positivity) (hf i))).trans ?_
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h : I.card*2^(50*p.A) ≤ 2^(90*p.A) := by
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← pow_add]
    have := hp.scales
    have := Nat.lt_two_pow_self (n := p.t)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h

end Plan

end PolylogExtractors.MultiShift

end

/-! ## Absorbing the index and scale counts -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

open MultiShift
variable {p : Plan}

theorem few (hp : p.Valid) : 2^p.t ≤ 2^p.A := by
  have ha := hp.pos
  have h (k : ℕ) : 2*k ≤ 2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have : 1 ≤ 2^k := Nat.one_le_pow k 2 (by decide)
      rw [pow_succ]
      by_cases hk : k = 0
      · subst k; decide
      omega
  exact hp.scales.trans (h p.A)

theorem cost (hp : p.Valid) {s d v : ℕ} (hs : s ≤ 2^p.t) (hd : d+2*p.A ≤ v) :
    (s:ℝ)^2 * (1/2^v) ≤ 1/2^d := by
  refine le_trans ?_ (History.Schedule.scaled_fee (a := 2*p.A) (c := v) (by omega))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Nat.mul_comm 2, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs.trans (few hp)) _

theorem streams (hp : p.Valid) {s : ℕ} (hs : s ≤ 2^p.t) :
    (p.t:ℝ) * ((s:ℝ)^2 * (1/2^(256*p.A))) ≤ 1/2^(100*p.A) := by
  have ht : p.t ≤ 2^p.A := (Nat.lt_two_pow_self (n := p.t)).le.trans (few hp)
  refine le_trans ?_ (History.Schedule.scaled_fee (by omega : p.A+100*p.A ≤ 200*p.A))
  exact mul_le_mul (by exact_mod_cast ht) (cost hp hs (by omega))
    (by positivity) (by positivity)

end PolylogExtractors.Matched

end

/-! ## Resampling a block while retaining all disjoint blocks -/

section

namespace PolylogExtractors.MultiShift
open Finset

variable {D w s v k : ℕ}

/-- Extend by zero outside the block starting at s. -/
@[expose] def put (D s : ℕ) (y : Word w) : Word D :=
  fun i => if s ≤ i.val then digit y (i.val-s) else 0

theorem read_put (h : s+w ≤ D) (y : Word w) :
    window w s (put D s y) = y := by
  funext i
  rw [window,digit,dite_eq_left (show s+i.val < D by omega)]
  simp [put, Window.get]

theorem disjoint_put (h : k+v ≤ s ∨ s+w ≤ k) (x : Word D) (y : Word w) :
    window v k (x + put D s y) = window v k x := by
  suffices window v k (put D s y) = 0 by rw [Window.add, this, add_zero]
  funext i
  simp only [window, digit, put, Pi.zero_apply]
  split
  · split
    · rw [dite_eq_right (by omega)]
    · rfl
  · rfl

theorem resample (h : s+w ≤ D) (F : Word D → Word w → ℝ)
    (hF : ∀ x y z, F (x+put D s (w := w) y) z = F x z) :
    avg (fun x => F x (window w s x)) = avg (fun x => avg (F x)) := by
  calc
    _ = avg (fun y : Word w => avg fun x =>
        F (x+put D s y) (window w s (x+put D s y))) := by
      rw [← Avg.const (X := Word w) (avg (fun x => F x (window w s x)))]
      exact Avg.cong fun y => (translate (fun x => F x (window w s x)) _).symm
    _ = _ := by
      rw [Avg.interchange]
      refine Avg.cong fun x => ?_
      simp only [Window.add, read_put h, hF]
      exact Avg.reindex (Equiv.addLeft _) (F x)

end PolylogExtractors.MultiShift

end

/-! ## A common translate and a sequence of disjoint seed blocks -/

section

namespace PolylogExtractors.MultiShift
open Finset

/-- Common interface for the interpolation and quotient constructions. -/
structure Seeds (p : Plan) (D : ℕ) (ι : Type) where
  /-- Number of seed bits assigned to each scale. -/
  width : ℕ → ℕ
  /-- Starting bit of each scale's disjoint seed block. -/
  start : ℕ → ℕ
  /-- Convert a scale's block and sample index into two field elements for shifting. -/
  seed : (j : ℕ) → Word (width j) → ι → Word (p.s j+p.s j)
  fit : ∀ j, j < p.t → start j + width j ≤ D
  sep : ∀ i j, i < j → start i + width i ≤ start j

namespace Seeds

variable {D m : ℕ} {p : Plan} {ι : Type} (Y : Seeds p D ι)

/-- At each scale we compare only as many tests as the arity of that scale. -/
@[expose] def Sound (I : Finset ι) : Prop :=
  ∀ j, j < p.t → ∀ U ⊆ I, U.card ≤ arity j →
    Good U (Y.seed j) (1/2^(200*p.A))

/-- Sum the shifts for index `i` generated by the first k seed blocks. -/
@[expose] def moves (k m : ℕ) (x : Word D) (i : ι) : Word m :=
  ∑ j : Fin k, shift (p.sIndex j.val) m
    (Y.seed j.val (window (Y.width j.val) (Y.start j.val) x) i)

/-- Translate the common word by the first k shifts for the chosen index. -/
@[expose] def sample (k : ℕ) (x : Word D × Word m) (i : ι) : Word m :=
  x.2 + Y.moves k m x.1 i

theorem sample_next (j : ℕ) (x : Word D × Word m) (i : ι) :
    Y.sample (j+1) x i = Y.sample j x i +
      shift (p.sIndex j) m (Y.seed j (window (Y.width j) (Y.start j) x.1) i) := by
  simp only [sample, moves, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, add_assoc]

theorem sample_fixed (j : ℕ) (x : Word D) (y : Word (Y.width j)) (u : Word m) (i : ι) :
    Y.sample j (x + put D (Y.start j) y,u) i = Y.sample j (x,u) i := by
  unfold sample moves
  congr 1
  refine sum_congr rfl fun a _ => ?_
  exact congrArg (fun z => shift (p.sIndex a.val) m (Y.seed a.val z i))
    (disjoint_put (.inl (Y.sep _ _ a.isLt)) x y)

theorem restart {j : ℕ} (hj : j < p.t) (S : Finset ι) (f : ι → Word m → ℝ) :
    avg (fun x => ∏ i ∈ S, f i (Y.sample (j+1) x i)) =
    avg (fun x => avg fun y => ∏ i ∈ S,
      f i (Y.sample j x i + shift (p.sIndex j) m (Y.seed j y i))) := by
  let F (x : Word D) (y : Word (Y.width j)) :=
    avg fun u : Word m => ∏ i ∈ S,
      f i (Y.sample j (x,u) i + shift (p.sIndex j) m (Y.seed j y i))
  have H := resample (Y.fit j hj) F (by
    intro x y z
    simp only [F, Y.sample_fixed])
  rw [Avg.product, Avg.product]
  simp only [sample_next]
  refine H.trans (Avg.cong fun x => ?_)
  exact Avg.interchange _

end Seeds

end PolylogExtractors.MultiShift

end

/-! ## Disjoint windows of field elements and of addresses -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable (p : Plan)

theorem a_succ (j : ℕ) : p.aStart (j+1) = p.aStart j + p.aSize j := by
  simp only [aStart, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, add_assoc]

theorem a_mono : Monotone p.aStart :=
  monotone_nat_of_le_succ fun j => by rw [p.a_succ]; exact Nat.le_add_right _ _

theorem a_sep (i j : ℕ) (h : i < j) : p.aStart i + p.aSize i ≤ p.aStart j :=
  (p.a_succ i).symm.le.trans (p.a_mono h)

theorem z_succ (j : ℕ) : p.zStart (j+1) = p.zStart j + p.eSize j := by
  simp only [zStart, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, add_assoc]

theorem z_mono : Monotone p.zStart :=
  monotone_nat_of_le_succ fun j => by rw [p.z_succ]; exact Nat.le_add_right _ _

theorem z_sep (i j : ℕ) (h : i < j) : p.zStart i + p.eSize i ≤ p.zStart j :=
  (p.z_succ i).symm.le.trans (p.z_mono h)

variable {ι : Type}

/-- The address specifies interpolation coefficients for the two seeds. -/
@[expose] def interpolation (i : ι → Word p.b) : Seeds p p.addr ι where
  width := p.aSize
  start := p.aStart
  seed j z a := p.keys j (i a) z
  fit j hj := p.a_sep j p.t hj
  sep := p.a_sep

/-- All prefixes use the same field element, translated by their offsets. -/
@[expose] def ratios (β : ι → K p.J) : Seeds p p.L ι where
  width := p.eSize
  start := p.zStart
  seed j z a := quotient (p.eIndex j) (p.s j+p.s j)
    (z + window (p.eSize j) (p.zStart j) (p.encode (β a)))
  fit j hj := (p.z_sep j p.t hj).trans p.z_bound
  sep := p.z_sep

end Plan

end PolylogExtractors.MultiShift

end

/-! ## Field dimension and the coordinate projections used in prefix tests -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable (p : Plan)

theorem L_scales : 256*p.A*p.t ≤ p.L := by
  have h (i : Fin p.t) : 256*p.A ≤ p.eSize i.val := by
    have := p.z_low i.val
    unfold eSize
    omega
  have hs := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm] at hs
  exact (hs.trans (Nat.le_add_left _ p.d)).trans p.z_bound

theorem zCoord_add (j : ℕ) (x y : K p.J) :
    p.zCoord j (x+y) = p.zCoord j x + p.zCoord j y := by
  simp only [zCoord, map_add, Window.add]

theorem zCoord_onto {j : ℕ} (hj : j < p.t) : Function.Surjective (p.zCoord j) := by
  have hf := (p.z_sep j p.t hj).trans p.z_bound
  unfold eSize at hf
  intro y
  let w := put p.L (p.zStart j) (bits (p.eIndex j) y)
  refine ⟨p.decode w, ?_⟩
  have e : p.encode (p.decode w) = w := LinearEquiv.apply_symm_apply _ _
  rw [zCoord, e]
  have h : p.zStart j + p.e j ≤ p.L := by omega
  exact (congrArg (bits (p.eIndex j)).symm (read_put h (bits _ y))).trans
    (LinearEquiv.symm_apply_apply _ _)

theorem direction_zero_block {m j : ℕ} (hj : (j+1)*p.L ≤ m) :
    Function.Surjective (window (n := p.padded m) p.L (j*p.L)) := by
  rw [Nat.succ_mul] at hj
  exact fun x => ⟨_, read_put (hj.trans (p.padded_bounds m).1) x⟩

end Plan

end PolylogExtractors.MultiShift

end
