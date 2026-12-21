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
