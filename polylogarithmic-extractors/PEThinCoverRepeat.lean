module

public import PERankUnionMatrix
import PEAvoidKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finiteness

public section
noncomputable section

/-! # A nonsurjective linear read has distance at least one half from uniform -/

section

open Classical

namespace PolylogExtractors

namespace Repair

open Finset Lengths

variable {n m k l s u : ℕ} {A : Word n → Word m} {H : Word s → Word n → Word m}

/-- Test membership in the image. -/
@[expose] def imageBit (A : Word n → Word m) (z : Word m) : ℝ :=
  if z ∈ Set.range A then 1 else 0

/-- Indicator of deficiency. -/
@[expose] def bad (A : Word n → Word m) : ℝ :=
  if Function.Surjective A then 0 else 1

theorem image_cost (b : ∀ x y, A (x+y) = A x + A y) :
    bad A ≤ 2*(1-avg (imageBit A)) := by
  rw [bad]
  split
  · have e : avg (imageBit A) ≤ 1 := Avg.le fun _ => by
      unfold imageBit
      split <;> norm_num
    linarith
  next k =>
    unfold Function.Surjective at k
    push Not at k
    obtain ⟨w,e⟩ := k
    have a : avg (fun x => imageBit A x + imageBit A (x+w)) ≤ 1 := by
      apply Avg.le
      intro x
      have d : x ∈ Set.range A → x+w ∉ Set.range A := by
        rintro ⟨r,rfl⟩ ⟨t,h⟩
        apply e (r+t)
        rw [b,h,← add_assoc]
        have u : A r + A r = 0 := funext fun _ => CharTwo.add_self_eq_zero _
        rw [u,zero_add]
      by_cases m : x ∈ Set.range A
      · simp [imageBit,m,d m]
      simp only [imageBit,ite_eq_right m,zero_add]
      split <;> norm_num
    have r : avg (fun x => imageBit A (x+w)) = avg (imageBit A) :=
      Avg.reindex (Equiv.addRight w) (imageBit A)
    rw [Avg.add,r] at a
    linarith

theorem bad_mass (h : Strong H k u) (L : Word l → Word n) (i : Function.Injective L)
    (p : ∀ x y, L (x+y) = L x + L y) (g : k ≤ l) :
    avg (fun r => bad (H r ∘ L)) ≤ 2*(1/(2:ℝ)^u) := by
  let T := fun r => imageBit (H r ∘ L)
  have a : ∀ r z, 0 ≤ T r z ∧ T r z ≤ 1 := by
    intro r z
    unfold T imageBit
    split <;> norm_num
  have c : TV.score (fair s) (marginalLaw (fair l) L)
      (fun _ _ => 1) (fun r _ => r) H T ≤ 1/(2:ℝ)^u := by
    exact (TV.bounded a).trans (h.2 _ (Ordered.image_source _ i g))
  rw [hash_score] at c
  apply (Avg.mono (g := fun r => 2*(1-avg (T r))) (fun r =>
    image_cost (A := H r ∘ L) (fun x y => by simp only [Function.comp_apply,p,h.1]))).trans
  rw [Avg.cmul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ c) (by norm_num)
  apply Avg.mono
  intro r
  rw [Ordered.uniform_pull]
  refine Avg.ge fun x => ?_
  have d : H r (L x) ∈ Set.range (H r ∘ L) := ⟨x,rfl⟩
  simp only [T,imageBit,ite_eq_left d,le_refl]
end Repair
end PolylogExtractors

end

/-! ## Failure of surjectivity on an embedded source -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

theorem source_bound {l V : ℕ} {R : Word s → Word N → Word w}
    (hr : Strong R k V) (L : Word l → Word N)
    (hl : Function.Injective L) (ha : ∀ x y, L (x+y) = L x + L y) (hk : k ≤ l) :
    avg (fun r => if Function.Surjective (R r ∘ L) then 0 else 1) ≤ 2*(1/(2:ℝ)^V) :=
  Repair.bad_mass hr L hl ha hk

end PolylogExtractors.Avoid

end

/-! ## Counting seeds for which the restriction fails to be onto -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

theorem image_count {l V : ℕ} {R : Word s → Word N →ₗ[𝔽] Word w}
    (hr : Strong (fun r => R r) k V) (L : Word l →ₗ[𝔽] Word N)
    (hl : Function.Injective L) (hk : k ≤ l) (T : Finset (Word s))
    (hd : ∀ r ∈ T, ¬ Function.Surjective (R r ∘ L)) :
    T.card * 2^V ≤ 2 * 2^s := by
  have h := source_bound hr L hl (map_add L) hk
  have count : (T.card:ℝ) ≤ ∑ r, if Function.Surjective (R r ∘ L) then 0 else 1 := by
    calc
      _ = ∑ r, if r ∈ T then (1:ℝ) else 0 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun r _ => ?_
        by_cases hm : r ∈ T
        · simp only [hm, ↓reduceIte, hd r hm, le_refl]
        · rw [ite_eq_right hm]
          split <;> simp
  unfold avg at h
  have hc : Fintype.card (Word s) = 2^s := by simp [Word]
  rw [hc, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)] at h
  exact_mod_cast (mul_le_mul_of_nonneg_right count (by positivity : (0:ℝ) ≤ 2^V)).trans h

end PolylogExtractors.Avoid

end

/-! ## Counting seeds with a nonzero output frequency mapping into a prescribed coset -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

theorem coset_count {V : ℕ} {R : Word s → Word N →ₗ[𝔽] Word w}
    (hr : Strong (fun r => R r) k V)
    (T : Finset (Word s)) (a : Word s → Word w) (ha : ∀ r ∈ T, a r ≠ 0)
    (E : Word b →ₗ[𝔽] Word N) (z : Word N) (f : Word s → Word b)
    (he : ∀ r ∈ T, Flat.transpose (R r) (a r) = z + E (f r))
    (hk : b+1+k ≤ N) : T.card * 2^V ≤ 2 * 2^s := by
  obtain ⟨l,hn,L,hl,h⟩ := space E z
  refine image_count hr L hl (by omega) T fun r hT => deficient _ _ (ha r hT) ?_
  intro x
  rw [he r hT, h]

end PolylogExtractors.Avoid

end

/-! ## Witnesses on a large seed set give a spread piece of dimension at least `N−k` -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

private theorem incompatible {a c : ℕ} (hH : 1 ≤ H)
    (ha : 2^s < a*2^H) (hb : a ≤ c*2^H) (hc : c*2^(8*H) ≤ 2*2^s) : False := by
  have e : 2*2^s < 2*(c*2^H*2^H) :=
    Nat.mul_lt_mul_of_pos_left (ha.trans_le (Nat.mul_le_mul_right _ hb)) (by decide)
  refine (not_lt_of_ge hc) (e.trans_le ?_)
  rw [mul_assoc c, mul_left_comm 2 c, ← pow_add, ← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

open Boxes in
theorem piece {R : Word s → Word N →ₗ[𝔽] Word w}
    (hr : Strong (fun r => R r) k (8*H))
    (T : Finset (Word s)) (a : Word s → Word w) (ha : ∀ r ∈ T, a r ≠ 0)
    (hH : 1 ≤ H) (hN : 1 ≤ N) (ht : 2^s < T.card*2^H) :
    ∃ b ≤ N, N ≤ b+k ∧
      ∃ E : Word b →ₗ[𝔽] Word N, Function.Injective E ∧
      ∃ (z : Word N) (μ : Word s → ℝ) (f : Word s → Word b),
        Source μ 0 ∧ Spread μ f ((H:ℝ)/N) ∧
        ∀ x, 0 < μ x → x ∈ T ∧ Flat.transpose (R x) (a x) = z + E (f x) := by
  have tc : 0 < T.card := Nat.pos_of_mul_pos_right ((Nat.two_pow_pos _).trans ht)
  have hw : 0 < wt (fun _ => 1) T := by simpa [wt] using tc
  have hp : 0 < (H:ℝ)/N := by positivity
  obtain ⟨U,hu,hv,b,hb,E,hE,z,f,hf,hs⟩ :=
    Boxes.piece (fun r => Flat.transpose (R r) (a r)) le_rfl hp (fun _ => zero_le_one) hw
  have hU : 0 < wt (fun _ => 1) U := (mul_pos (by positivity) hw).trans_le hv
  have hv' : T.card ≤ U.card*2^H := by
    rw [div_mul_cancel₀ _ (by positivity), Real.rpow_neg (by norm_num),
      Real.rpow_natCast, inv_mul_le_iff₀ (by positivity), mul_comm] at hv
    simp [wt] at hv
    exact_mod_cast hv
  refine ⟨b,hb,?_,E,hE,z,_,f,is_source (fun _ => zero_le_one) hU,hs,?_⟩
  · by_contra! hn
    exact incompatible hH ht hv' (coset_count hr U a (fun r h => ha r (hu h))
      E z f hf (by omega))
  · intro x hx
    have hm : x ∈ U := by
      by_contra hn
      simp [Boxes.cond, hn] at hx
    exact ⟨hu hm, hf x hm⟩

end PolylogExtractors.Avoid

end

/-! ## Witness sets for a read and a prescribed transcript -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

variable {M r : ℕ} {g : Word M → ℕ}
variable {Z : Word N →ₗ[𝔽] Word M} {B B' : Submodule 𝔽 (Word M)}

/-- Inputs whose image coset modulo `B` contains a word of cost at most `r`. -/
@[expose] def tube (Z : Word N →ₗ[𝔽] Word M) (B : Submodule 𝔽 (Word M))
    (g : Word M → ℕ) (r : ℕ) : Finset (Word N) :=
  univ.filter fun x => ∃ y ∈ B, g (Z x + y) ≤ r

@[simp] theorem mem {x : Word N} :
    x ∈ tube Z B g r ↔ ∃ y ∈ B, g (Z x + y) ≤ r := by simp [tube]

theorem zero (hg : Thick.Triangle g) : 0 ∈ tube Z B g r :=
  mem.mpr ⟨0,B.zero_mem, by rw [map_zero,add_zero,hg.1]; exact Nat.zero_le _⟩

theorem pair (hg : Thick.Triangle g) {x y : Word N} {t : ℕ}
    (hx : x ∈ tube Z B g r) (hy : y ∈ tube Z B g t) :
    x+y ∈ tube Z B g (r+t) := by
  obtain ⟨a,ha,he⟩ := mem.mp hx
  obtain ⟨c,hc,hf⟩ := mem.mp hy
  refine mem.mpr ⟨a+c,B.add_mem ha hc,?_⟩
  rw [map_add, add_add_add_comm]
  exact (hg.2 _ _).trans (Nat.add_le_add he hf)

theorem collect (hg : Thick.Triangle g) {I : Type} (A : Finset I) (f : I → Word N)
    (hf : ∀ i ∈ A, f i ∈ tube Z B g r) :
    (∑ i ∈ A, f i) ∈ tube Z B g (A.card*r) := by
  induction A using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero hg
  | @insert i A hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_comm (A.card*r)]
    exact pair hg (hf i (mem_insert_self ..))
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem remove {x : Word N} (hx : x ∈ tube Z (B ⊔ B') g r) :
    ∃ c : B', ∃ a ∈ B, g (Z x + (a+c.val)) ≤ r := by
  obtain ⟨a,ha,hg⟩ := mem.mp hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ha
  exact ⟨⟨v,hv⟩,u,hu,hg⟩

theorem equal_remove (hg : Thick.Triangle g) {x y : Word N} {c : B'}
    (hx : ∃ a ∈ B, g (Z x + (a+c.val)) ≤ r)
    (hy : ∃ a ∈ B, g (Z y + (a+c.val)) ≤ r) :
    x+y ∈ tube Z B g (2*r) := by
  obtain ⟨u,hu,ha⟩ := hx
  obtain ⟨v,hv,hb⟩ := hy
  refine mem.mpr ⟨u+v,B.add_mem hu hv,?_⟩
  have h := (hg.2 _ _).trans (Nat.add_le_add ha hb)
  rw [add_add_add_comm, add_add_add_comm u, ZModModule.add_self, add_zero] at h
  rw [map_add, two_mul]
  exact h

end PolylogExtractors.Avoid

end

/-! ## Counting sums and retaining `2^⌊N/4⌋` values after differencing -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

theorem count {a : ℕ} (hk : 8*k ≤ N) (hb : N ≤ b+k)
    (hu : (2:ℝ)^b ≤ (a:ℝ)*2^((b:ℝ)/↑(4:ℕ))) :
    2^(N/4)*2^(N/4) ≤ a := by
  have hf : 4*(N/4+N/4) + b ≤ 4*b := by omega
  have hs : (↑(N/4+N/4 : ℕ) : ℝ) + ↑b / ↑(4:ℕ) ≤ b := by
    have h : (4:ℝ)*↑(N/4+N/4 : ℕ) + b ≤ 4*b := by exact_mod_cast hf
    norm_num at h ⊢
    linarith
  rw [← pow_add]
  suffices h : (2:ℝ)^(N/4+N/4) ≤ a by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^((b:ℝ)/↑(4:ℕ)) by positivity)
  refine le_trans ?_ hu
  rw [← Real.rpow_natCast (2:ℝ) (N/4+N/4), ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_natCast (2:ℝ) b]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two hs

/-- One representative for each occupied class gives an injection into
pairs of a class and a within-class difference. -/
theorem pack {X Y : Type} [Fintype Y] {A : Finset X} (c : X → Y)
    (F : X → Word N) (B : Finset (Word N)) (hf : Set.InjOn F A)
    (h : ∀ x ∈ A, ∀ y ∈ A, c x = c y → F x + F y ∈ B) :
    A.card ≤ Fintype.card Y * B.card := by
  by_cases hX : Nonempty X
  · let : Nonempty X := hX
    have choice (y : Y) (hy : y ∈ A.image c) : ∃ x ∈ A, c x = y :=
      mem_image.mp hy
    choose! r hr using choice
    let e (x : X) := (c x, F x + F (r (c x)))
    have he : Set.MapsTo e A ↑((univ : Finset Y) ×ˢ B) := by
      intro x hx
      have hm := hr (c x) (mem_image_of_mem c hx)
      exact mem_product.mpr ⟨mem_univ _, h x hx _ hm.1 hm.2.symm⟩
    have hi : Set.InjOn e A := by
      intro x hx y hy hxy
      have h₁ : c x = c y := congrArg Prod.fst hxy
      have h₂ : F x + F (r (c x)) = F y + F (r (c y)) := congrArg Prod.snd hxy
      rw [h₁] at h₂
      exact hf hx hy (add_right_cancel h₂)
    simpa only [card_product,card_univ] using card_le_card_of_injOn e he hi
  · have ha : A = ∅ := eq_empty_iff_forall_notMem.mpr fun x _ => hX ⟨x⟩
    simp [ha]

end PolylogExtractors.Avoid

end

/-! ## Eliminate the cost of a space of additional queries by differencing -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

variable {M r : ℕ} {g : Word M → ℕ}
variable {Z : Word N →ₗ[𝔽] Word M} {B B' : Submodule 𝔽 (Word M)}

theorem large {I : Type} (A : Finset I) (F : I → Word N)
    (ha : 2^(N/4)*2^(N/4) ≤ A.card) (hi : Function.Injective F)
    (hg : Thick.Triangle g) (hc : Module.finrank 𝔽 B' ≤ N/4)
    (hw : ∀ x ∈ A, F x ∈ tube Z (B ⊔ B') g r) :
    2^(N/4) ≤ (tube Z B g (2*r)).card := by
  choose! c h using fun x hx => remove (hw x hx)
  have hpack := pack c F (tube Z B g (2*r)) hi.injOn fun x hx y hy he => by
    have e := h x hx
    rw [he] at e
    exact equal_remove hg e (h y hy)
  have hb : Fintype.card B' ≤ 2^(N/4) := by
    rw [Module.card_eq_pow_finrank (K := 𝔽), ZMod.card]
    exact Nat.pow_le_pow_right (by decide) hc
  exact Nat.le_of_mul_le_mul_left (ha.trans (hpack.trans (Nat.mul_le_mul_right _ hb)))
    (Nat.two_pow_pos _)

theorem sum_witness {p : ℕ} {T : Finset (Word s)} {E : Word b →ₗ[𝔽] Word N}
    {z : Word N} {f : Word s → Word b} {μ : Word s → ℝ} {V : Word s → Word N}
    (hg : Thick.Triangle g) (hv : ∀ x ∈ T, V x ∈ tube Z B g 1)
    (hs : ∀ x, 0 < μ x → x ∈ T ∧ V x = z + E (f x))
    {y : Word b} (hy : ∃ u : Fin p → Word s, (∀ i, 0 < μ (u i)) ∧ ∑ i, f (u i) = y) :
    p • z + E y ∈ tube Z B g p := by
  obtain ⟨u,hu,rfl⟩ := hy
  have h := collect hg univ (fun i => V (u i)) (fun i _ => hv _ (hs _ (hu i)).1)
  have hh (i) := (hs _ (hu i)).2
  simpa only [hh,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,← map_sum,mul_one] using h

end PolylogExtractors.Avoid

end

/-! ## Repeating to a fixed fractional deficit -/

section

open Classical Finset
namespace PolylogExtractors.Thick.Thin

theorem repeated : ∃ C : ℕ, 1 ≤ C ∧ ∀ J b p : ℕ, ∀ α : ℝ, 1 ≤ J → 0 < α → α ≤ 1 →
    (C:ℝ)*scale J/α ≤ p →
    ∀ {m : ℕ} {μ : Word m → ℝ} {a : Word m → Word b}, Source μ 0 → Spread μ a α →
      WalshRank.SumBound p μ a ((2:ℝ)^((b:ℝ)/(↑(4*J : ℕ) : ℝ))) := by
  obtain ⟨C,hC,rep⟩ := Flat.fractional
  refine ⟨⌈C⌉₊,Nat.ceil_pos.mpr hC,?_⟩
  intro J b p α hJ hα hu hp m μ a hμ hs
  have hl : Real.logb 2 (2*(↑(4*J:ℕ):ℝ)) ≤ scale J := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity), Real.rpow_natCast]
    unfold scale
    rw [pow_add]
    have h := Nat.le_pow_clog (by decide : 1 < 2) (2*J)
    exact_mod_cast (show 2*(4*J) ≤ 2^20*2^Nat.clog 2 (2*J) by omega)
  have hb : C*Real.logb 2 (2*(↑(4*J:ℕ):ℝ))/α ≤ p := by
    apply le_trans _ hp
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hl hC.le).trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))) hα.le
  exact (rep (4*J) b p α (by omega) hα hu hb).2 _ _ μ a hμ hs

end PolylogExtractors.Thick.Thin

end
