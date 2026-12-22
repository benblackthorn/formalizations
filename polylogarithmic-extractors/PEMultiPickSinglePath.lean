module

public import Mathlib.Data.Finset.Card
public import PEMultiPickExtend
public import PEMultiPickTags

public section
noncomputable section

/-! # Applying the repeated-tag estimate after selecting a half of the sites -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {κ X Y : Type} [Fintype X] [Fintype Y] {e f l : ℕ} {J K H : Finset κ}
  {p : X → ℝ} {q : Y → ℝ} {S : Finset X} {T : Finset Y}

/-- The two weights can depend on the entire inputs. The mask itself only
sees the addresses of the indicated sites. -/
theorem mask_sites {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
    (hc : MaskTagCorrelation l mul c) (hg : 1 ≤ J.card)
    (half : J.card = (H.card+1)/2) (hw : 2*J.card ≤ 2^(e/2))
    (sub : J ⊆ H) (h : J ⊆ K) (hk : K.card ≤ 3*J.card) (he : e ≤ 2*f*l)
    (tag : κ → Word (e/2)) (β : κ → Word f →ₗ[ZMod 2] ZMod 2) (hb : ∀ j ∈ H, β j ≠ 0)
    (a : X → κ → Site e f l) (b : Y → κ → Site e f l)
    (hp : Source p 0) (hq : Source q 0) (ha : BundleCaps p S K a) (hd : BundleCaps q T K b)
    (F : X → Y → ℂ) (hf : ∀ x y, ‖F x y‖ ≤ 1)
    (same : ∀ x x' y y',
      (∀ j ∈ H, (a x j).1 = (a x' j).1) → (∀ j ∈ H, (b y j).1 = (b y' j).1) →
        F x y = F x' y')
    (many : ∀ x y, F x y ≠ 0 → J.card ≤ 100 * (J.filter (singleAt tag H (a x) (b y))).card) :
    against (boxTable p q S T (fun x y => F x y * ∏ j ∈ H,
      if β j (taggedProduct mul c (tag j) (a x j + b y j)) = 0 then (1:ℂ) else -1))
      (tagError J.card e) := by
  obtain ⟨G,cover⟩ := number_half sub
  obtain ⟨M,hM,hn,hits⟩ := extend_mask (fun x => address H (a x)) (fun y => address H (b y))
    F hf (fun x x' y y' h₁ h₂ => same x x' y y' (address_eq h₁) (address_eq h₂))
  have good : ∀ i j, M i j ≠ 0 → J.card ≤ 100 * (univ.filter fun u =>
      TagSingle (restrictTag H tag) (i+j) (G u)).card := by
    intro i j hm
    obtain ⟨x,y,rfl,rfl,hxy⟩ := hits i j hm
    exact (many x y hxy).trans (Nat.mul_le_mul_left _ (count_single cover tag (a x) (b y)))
  have slack : 25*((J.card:ℝ)-J.card) ≤ tagSlack*J.card := by
    rw [sub_self,mul_zero]
    unfold tagSlack
    positivity
  have corr := mask_box hc hg half hw (restrictTag H tag) G
    (fun u => β (H.equivFin.symm u).val)
    (fun u => hb _ (H.equivFin.symm u).property)
    (fun x => renumber H (a x)) (fun y => renumber H (b y)) hp hq
    (ha.raw hp.1 h hk he slack cover) (hd.raw hq.1 h hk he slack cover) M hn good
  refine Eq.mp (congrArg (fun P => against (boxTable p q S T P) (tagError J.card e)) ?_) corr
  funext x y
  rw [← prod_coe_sort H,← H.equivFin.symm.prod_comp,← hM x y]
  rfl

end PolylogExtractors.Mosaic.Joint

end

/-! ## Converting a masked correlation to a real rectangle estimate -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

open Boxes

variable {X Y : Type} [Fintype X] [Fintype Y]
  {p : X → ℝ} {q : Y → ℝ} {S : Finset X} {T : Finset Y}
  {W : X → Y → ℂ} {δ : ℝ}

theorem real_box (M : X → Y → ℝ) (h : against (boxTable p q S T W) δ)
    (eq : ∀ x y, W x y = M x y) :
    |onBox p q (S,T) M| ≤ δ := by
  have b := h (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  rw [boxTable_sum] at b
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simpa only [mul_one,eq,Complex.ofReal_mul,Complex.ofReal_sum,onBox] using b

theorem masked_box (hp : Source p 0) (hq : Source q 0)
    (good : X → Y → Prop) (M : X → Y → ℝ) (hm : ∀ x y, |M x y| = 1)
    (main : |onBox p q (S,T) (fun x y => if good x y then M x y else 0)| ≤ δ)
    (rare : ∀ y, wt p (S.filter fun x => ¬good x y) ≤ δ) :
    |onBox p q (S,T) M| ≤ 2*δ := by
  have nnδ : 0 ≤ δ := (abs_nonneg _).trans main
  let F (x : X) (y : Y) := if good x y then (0:ℝ) else M x y
  have small : |onBox p q (S,T) F| ≤ δ := by
    unfold onBox
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ y ∈ T, q y*δ) ?_ ?_)
    · refine sum_le_sum fun y _ => ?_
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (rare y) (hq.1 y))
      rw [wt,sum_filter,mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul,abs_of_nonneg (mul_nonneg (hp.1 x) (hq.1 y))]
      by_cases hh : good x y <;> simp [F,hh,hm,mul_comm]
    rw [← sum_mul]
    exact mul_le_of_le_one_left nnδ ((up hq.1 (subset_univ T)).trans_eq hq.2.1)
  rw [two_mul]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add main small))
  unfold onBox
  rw [← sum_add_distrib]
  refine congrArg abs (sum_congr rfl fun x _ => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold F
  by_cases h : good x y <;> simp [h]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Count distinct addresses by the sizes of their fibres -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I A : Type} [DecidableEq A] {K D J : Finset I} {z : I → A}

theorem repeated (sub : D ⊆ K)
    (repeatAt : ∀ i ∈ D, ∃ j ∈ K, j ≠ i ∧ z j = z i) :
    2*(K.image z).card + D.card ≤ 2*K.card := by
  have maps : Set.MapsTo z ↑D ↑(K.image z) := fun _ hi => mem_image_of_mem z (sub hi)
  have two : 2 * (K.image z).card = ∑ _ ∈ K.image z, 2 := by
    rw [sum_const,smul_eq_mul,mul_comm]
  rw [two,card_eq_sum_card_fiberwise maps,card_eq_sum_card_image z K,
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  have le := card_le_card (filter_subset_filter (fun i => z i = a) sub)
  by_cases h : (D.filter fun i => z i = a).Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨hd,eq⟩ := mem_filter.mp hi
    obtain ⟨j,hj,ne,hz⟩ := repeatAt i hd
    have big : 1 < (K.filter fun i => z i = a).card :=
      one_lt_card.mpr ⟨j,mem_filter.mpr ⟨hj,hz.trans eq⟩,i,mem_filter.mpr ⟨sub hd,eq⟩,ne⟩
    omega
  have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
  obtain ⟨i,hi,eq⟩ := mem_image.mp ha
  have pos : 0 < (K.filter fun i => z i = a).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩
  omega

theorem short_image (sub : J ⊆ K) (size : K.card ≤ 3*J.card)
    (P : I → Prop) (few : 100*(J.filter P).card < J.card)
    (dup : ∀ i ∈ J, ¬ P i → ∃ j ∈ K, j ≠ i ∧ z j = z i) :
    (K.image z).card ≤ 9*K.card/10 := by
  have a := repeated ((filter_subset (fun i => ¬ P i) J).trans sub)
    (fun i hi => dup i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  have b := card_filter_add_card_filter_not (s := J) P
  omega

end PolylogExtractors.Mosaic.Joint

end

/-! ## The address mass of bundles with few distinct sums -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Boxes

variable {I X : Type} [DecidableEq I] {e m : ℕ} {K : Finset I} {S : Finset X}
  {p : X → ℝ} {v : X → I → Word e}

omit [DecidableEq I] in
private theorem encode_addresses (u : I → Word e) (low : (K.image u).card ≤ m) :
    ∃ z : (K → Fin m) × (Fin m → Word e), ∀ i : K, z.2 (z.1 i) = u i.val := by
  let idx (i : K) : ↥(K.image u) := ⟨u i.val,mem_image_of_mem _ i.property⟩
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(K.image u) ≤ Fintype.card (Fin m) by
      simpa only [Fintype.card_coe,Fintype.card_fin] using low)
  let a (k : Fin m) : Word e := if hk : ∃ w, t w = k then hk.choose.val else 0
  refine ⟨(fun i => t (idx i),a),fun i => ?_⟩
  have ex : ∃ w, t w = t (idx i) := ⟨idx i,rfl⟩
  change a (t (idx i)) = _
  unfold a
  rw [dite_eq_left ex,t.injective ex.choose_spec]

theorem address_cap [Fintype X] (hp : Source p 0) (caps : Bundle p S K v e)
    (w : I → Word e) (D : Finset X) (sub : D ⊆ S)
    (few : ∀ x ∈ D, (K.image fun i => v x i + w i).card ≤ m) :
    wt p D ≤ (m:ℝ)^K.card * ((2:ℝ)^e)^m * bundleBound K.card e := by
  let C := (K → Fin m) × (Fin m → Word e)
  let decode (z : C) (i : K) := z.2 (z.1 i)
  let u (x : X) (i : K) := v x i + w i
  have maps : Set.MapsTo u ↑D ↑(univ.image decode) := by
    intro x hx
    obtain ⟨z,hz⟩ := encode_addresses _ (few x hx)
    exact mem_image.mpr ⟨z,mem_univ _,funext hz⟩
  have step (a : K → Word e) : wt p (D.filter fun x => u x = a) ≤ bundleBound K.card e := by
    rcases (D.filter fun x => u x = a).eq_empty_or_nonempty with h | ⟨x,hx⟩
    · rw [h,wt,sum_empty]
      unfold bundleBound
      positivity
    refine (up hp.1 ?_).trans (caps x)
    intro y hy
    refine mem_filter.mpr ⟨sub (mem_filter.mp hy).1,fun i hi => ?_⟩
    have eq := (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
    exact add_right_cancel (congrFun eq ⟨i,hi⟩)
  rw [wt,← sum_fiberwise_of_maps_to maps]
  refine (sum_le_sum (fun a _ => step a)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold bundleBound; positivity)
  have hc : (univ.image decode).card ≤ m^K.card * (2^e)^m := by
    refine card_image_le.trans_eq ?_
    rw [card_univ,show Fintype.card C = _ from Fintype.card_prod _ _,Fintype.card_fun,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    simp [Word,ZMod.card]
  exact_mod_cast hc

end PolylogExtractors.Mosaic.Joint

end

/-! ## The whole-bundle cap pays for the address list and its indices -/

section

namespace PolylogExtractors.Mosaic.Joint

variable {m k a e D u : ℕ}

theorem address_cost (hk : k = u*D) (ha : k ≤ 2^(2*a))
    (small : m ≤ 9*k/10) (wide : 318*(a:ℝ) ≤ tagSlack*e) :
    (m:ℝ)^k * ((2:ℝ)^e)^m * bundleBound k e ≤ rowError D e ^ u := by
  have lower : m ≤ 2^(2*a) := (show m ≤ k by omega).trans ha
  have hm : (m:ℝ) ≤ 2^(2*a) := by exact_mod_cast lower
  have hb : 0 ≤ bundleBound k e := by unfold bundleBound; positivity
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hm k) (by positivity)) hb) ?_
  unfold bundleBound rowError
  rw [← pow_mul,← pow_mul,← pow_add,← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  have s : 10*(m:ℝ) ≤ 9*k := by
    exact_mod_cast (show 10*m ≤ 9*k by omega)
  have se := mul_le_mul_of_nonneg_right s (Nat.cast_nonneg e)
  have ε : tagSlack ≤ 1/10 := by unfold tagSlack; norm_num
  have we := mul_le_mul_of_nonneg_right ε (Nat.cast_nonneg e)
  have narrow := mul_le_mul_of_nonneg_right (wide.trans we) (Nat.cast_nonneg k)
  have fee := mul_le_mul_of_nonneg_right we (Nat.cast_nonneg k)
  subst k
  push_cast at *
  linarith only [se,narrow,fee,show (0:ℝ) ≤ (u:ℝ)*D*e by positivity]

end PolylogExtractors.Mosaic.Joint

end

/-! ## The exceptional addresses on one pivot path -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Boxes
local notation "𝔽" => ZMod 2

variable {κ X Y : Type} [Fintype X] [Fintype Y] {e f l D u a : ℕ}
  {p : X → ℝ} {q : Y → ℝ} {S : Finset X} {T : Finset Y}
  {H G K : Finset κ} {tag : κ → Word (e/2)} {A : X → κ → Site e f l}
  {B : Y → κ → Site e f l} {mul : Word f → Word f → Word f}
  {c : Word (e/2) → Word e → Word f} {β : κ → Word f →ₗ[𝔽] 𝔽}

/-- At least 1% of `G` avoid simultaneous tag and summed address collisions in `H`. -/
@[expose] def singleEnough (tag : κ → Word (e/2)) (H G : Finset κ)
    (A : X → κ → Site e f l) (B : Y → κ → Site e f l) (x : X) (y : Y) :=
  G.card ≤ 100 * (G.filter (singleAt tag H (A x) (B y))).card

omit [Fintype X] [Fintype Y] in
theorem single_same (sub : G ⊆ H) (x x' : X) (y y' : Y)
    (left : ∀ j ∈ H, (A x j).1 = (A x' j).1)
    (right : ∀ j ∈ H, (B y j).1 = (B y' j).1) :
    singleEnough tag H G A B x y ↔ singleEnough tag H G A B x' y' := by
  have eq : G.filter (singleAt tag H (A x) (B y)) =
      G.filter (singleAt tag H (A x') (B y')) := by
    refine filter_congr fun i hi => forall_congr' fun k => forall_congr' fun hk => ?_
    rw [left _ hk,right _ hk,left _ (sub hi),right _ (sub hi)]
  unfold singleEnough
  rw [eq]

omit [Fintype Y] in
theorem few_singles [DecidableEq κ] (hp : Source p 0)
    (cap : BundleCaps p S K A) (hk : K.card = u*D)
    (ha : K.card ≤ 2^(2*a)) (wide : 318*(a:ℝ) ≤ tagSlack*e)
    (inc : G ⊆ K) (total : K.card ≤ 3*G.card)
    (same : ∀ i ∈ G, ∀ j ∈ H, tag j = tag i → j ∈ K) (y : Y) :
    wt p (S.filter fun x => ¬ singleEnough tag H G A B x y) ≤ rowError D e ^ u := by
  refine le_trans (address_cap hp cap.1 (fun i => (B y i).1) _ (filter_subset _ _) ?_)
    (address_cost hk ha le_rfl wide)
  intro x hx
  refine short_image inc total (singleAt tag H (A x) (B y))
    (lt_of_not_ge (mem_filter.mp hx).2) ?_
  intro i hi bad
  unfold singleAt at bad
  push Not at bad
  obtain ⟨j,hj,eq,hit,ne⟩ := bad
  exact ⟨j,same i hi j hj eq,ne,hit⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## Repeated-tag comparison on a single passing path -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Boxes
local notation "𝔽" => ZMod 2

variable {κ X Y : Type} [Fintype X] [Fintype Y] {e f l D u a : ℕ}
  {p : X → ℝ} {q : Y → ℝ} {S : Finset X} {T : Finset Y}
  {H G K : Finset κ} {tag : κ → Word (e/2)} {A : X → κ → Site e f l}
  {B : Y → κ → Site e f l} {mul : Word f → Word f → Word f}
  {c : Word (e/2) → Word e → Word f} {β : κ → Word f →ₗ[𝔽] 𝔽}

theorem passing_sites [DecidableEq κ] (hc : MaskTagCorrelation l mul c)
    (hp : Source p 0) (hq : Source q 0) (hA : BundleCaps p S K A) (hB : BundleCaps q T K B)
    (hk : K.card = u*D) (ha : K.card ≤ 2^(2*a)) (wide : 318*(a:ℝ) ≤ tagSlack*e)
    (he : e ≤ 2*f*l) (hg : 1 ≤ G.card)
    (half : G.card = (H.card+1)/2) (hw : 2*G.card ≤ 2^(e/2))
    (sub : G ⊆ H) (inc : G ⊆ K) (total : K.card ≤ 3*G.card)
    (same : ∀ i ∈ G, ∀ j ∈ H, tag j = tag i → j ∈ K)
    (hb : ∀ j ∈ H, β j ≠ 0) :
    |onBox p q (S,T) (fun x y => ∏ i ∈ H,
      sign (β i (taggedProduct mul c (tag i) (A x i + B y i)) = 0))| ≤
      2*rowError D e ^ u := by
  let good := singleEnough tag H G A B
  let F (x : X) (y : Y) := if good x y then (1:ℂ) else 0
  have corr := mask_sites hc hg half hw sub inc total he tag β hb A B hp hq hA hB F
    (by intro x y; unfold F; split <;> simp)
    (fun x x' y y' l r => if_congr (single_same sub x x' y y' l r) rfl rfl)
    (fun x y h => by
      by_contra hn
      exact h (ite_eq_right hn))
  refine masked_box hp hq good _ ?_ ?_ (few_singles hp hA hk ha wide inc total same)
  · intro x y
    rw [abs_prod]
    exact prod_eq_one fun _ _ => by unfold sign; split <;> simp
  refine le_trans (real_box _ corr ?_) (tag_to_rows (hk.symm.trans_le total))
  intro x y
  by_cases h : good x y
  · simp only [F,h,ite_true,one_mul,Complex.ofReal_prod]
    refine prod_congr rfl fun i _ => ?_
    unfold sign
    split_ifs <;> simp
  simp [F,h]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Fourier control of the numerical pivot path -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Boxes
local notation "𝔽" => ZMod 2

variable {I J B K X Y : Type} [Field K] [Algebra 𝔽 K] [Fintype K]
  [LinearOrder I] [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
  [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
  {S : Finset X} {T : Finset Y} {e f l m d a t : ℕ}
  {P U : Finset I} {mul : Word f → Word f → Word f}
  {c : Word (e/2) → Word e → Word f} {A : J → B → K}
  {π : Word f →ₗ[𝔽] K} {tag : Slot I J B → Word (e/2)}

/-- Mix projected tagged site products using the panel matrix and binary field coordinates. -/
@[expose] def readGrid (mul : Word f → Word f → Word f)
    (c : Word (e/2) → Word e → Word f) (A : J → B → K) (enc : K ≃ₗ[𝔽] Word d)
    (π : Word f →ₗ[𝔽] K) (tag : Slot I J B → Word (e/2))
    (z : Slot I J B → Site e f l) :=
  grid A enc π (fun v => taggedProduct mul c (tag v) (z v))

theorem single_path (hc : MaskTagCorrelation l mul c)
    (hA : Spreads A m) (enc : K ≃ₗ[𝔽] Word d) (onto : Function.Surjective π)
    (size : 100*(m:ℝ) ≤ tagSlack*Fintype.card B) (he : e ≤ 2*f*l)
    (hk : U.card * Fintype.card B ≤ 2^(2*a)) (wide : 318*(a:ℝ) ≤ tagSlack*e)
    (room : 2*(U.card*Fintype.card B) ≤ 2^(e/2))
    (same : ∀ i j, tag i = tag j → i.2 = j.2) (hp : Source p 0) (hq : Source q 0)
    (x : X → Slot I J B → Site e f l) (y : Y → Slot I J B → Site e f l)
    (hx : BundleCaps p S (bundles J B U) x) (hy : BundleCaps q T (bundles J B U) y)
    (pos : 0 < U.card*Fintype.card B) (r : I → Row J d)
    (hr : ∀ i ∈ U, r i ≠ 0 ∧ (active (r i)).card ≤ m) :
    |onBox p q (S,T) (fun u v =>
      ∏ i ∈ U, character (r i) (readGrid mul c A enc π tag (x u + y v) i))| ≤
      2*rowError (Fintype.card B) e ^ U.card := by
  obtain ⟨L,β,lo,nz,eq⟩ := many hA enc onto r hr
  obtain ⟨G,sub,inc,card,bd,k⟩ := choose_half size lo (fun i hi => (hr i hi).2)
  have hg : 1 ≤ G.card := by omega
  have hw := (Nat.mul_le_mul_left 2 ((card_le_card inc).trans_eq k)).trans room
  have main := passing_sites hc hp hq hx hy k (k.trans_le hk) wide he hg card hw sub inc bd
    (shared_panel same inc) nz
  refine le_trans (le_of_eq (congrArg abs (congrArg (onBox p q (S,T)) ?_))) main
  funext u v
  exact eq (fun i => taggedProduct mul c (tag i) (x u i + y v i))

end PolylogExtractors.Mosaic.Joint

end
