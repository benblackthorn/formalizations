module

public import PEThinCoverRepeat
import Mathlib.FieldTheory.Finiteness

public section
noncomputable section

/-! # Cardinality of the sums in a selected quotient -/

section

open Classical Finset
namespace PolylogExtractors.Thick.Thin

/-- Charge the relative error in the dimension increment b.
Rounding b/q at individual steps would lose the required bound. -/
theorem support {m b p q : ℕ} {μ : Word m → ℝ} {a : Word m → Word b}
    (hu : Source μ 0) (hs : WalshRank.SumBound p μ a ((2:ℝ)^((b:ℝ)/q))) :
    ∃ A : Finset (Word b), (2:ℝ)^b ≤ (A.card:ℝ)*2^((b:ℝ)/q) ∧
      ∀ y ∈ A, ∃ x : Fin p → Word m, (∀ i, 0 < μ (x i)) ∧ ∑ i, a (x i) = y := by
  let mass (w : Word b) := ∑ x : Fin p → Word m, if ∑ i, a (x i) = w then ∏ i, μ (x i) else 0
  have total : ∑ w, mass w = 1 := by
    unfold mass
    rw [sum_comm]
    simp only [Fintype.sum_ite_eq]
    rw [← Fintype.prod_sum (fun _ : Fin p => μ)]
    simp [hu.2.1]
  let A := univ.filter fun w => mass w ≠ 0
  refine ⟨A, ?_, ?_⟩
  · have tot : ∑ w ∈ A, mass w = 1 := by
      rw [← total]
      exact sum_subset (filter_subset _ _) fun w hw h => by
        by_contra hne
        exact h (mem_filter.mpr ⟨hw,hne⟩)
    have u : (1:ℝ) ≤ ∑ _w ∈ A, (2:ℝ)^((b:ℝ)/q)/2^b :=
      tot.ge.trans (sum_le_sum fun w _ => hs w)
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul] at u
    exact u
  · intro w hw
    have hn : mass w ≠ 0 := (mem_filter.mp hw).2
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨he, hp⟩ := ite_ne_right_iff.mp hx
    exact ⟨x, fun i => (hu.1 _).lt_of_ne (prod_ne_zero_iff.mp hp i (mem_univ i)).symm, he⟩

end PolylogExtractors.Thick.Thin

end

/-! ## From witnesses to many distinct directions of controlled cost -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

open Thick
variable {M : ℕ} {g : Word M → ℕ}
variable {Z : Word N →ₗ[𝔽] Word M} {B B' : Submodule 𝔽 (Word M)}

theorem directions {p : ℕ} {T : Finset (Word s)} {E : Word b →ₗ[𝔽] Word N}
    {z : Word N} {f : Word s → Word b} {μ : Word s → ℝ} {V : Word s → Word N}
    (hg : Triangle g) (hE : Function.Injective E)
    (hk : 8*k ≤ N) (hb : N ≤ b+k)
    (hc : Module.finrank 𝔽 B' ≤ N/4)
    (hv : ∀ x ∈ T, V x ∈ tube Z (B ⊔ B') g 1)
    (hs : ∀ x, 0 < μ x → x ∈ T ∧ V x = z + E (f x))
    (hμ : Source μ 0) (hu : WalshRank.SumBound p μ f ((2:ℝ)^((b:ℝ)/↑(4:ℕ)))) :
    2^(N/4) ≤ (tube Z B g (2*p)).card := by
  obtain ⟨A,ha,hy⟩ := Thin.support hμ hu
  apply large A (fun y => p • z + E y) (count hk hb ha) _ hg hc
  · exact fun y h => sum_witness hg hv hs (hy y h)
  · exact fun _ _ h => hE (add_left_cancel h)

/-- A common integer constant controls every width and precision. -/
theorem repetition : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {s b N H p : ℕ} {f : Word s → Word b} {μ : Word s → ℝ},
    1 ≤ H → H ≤ N → C*N ≤ p*H →
    Source μ 0 → Spread μ f ((H:ℝ)/N) →
    WalshRank.SumBound p μ f ((2:ℝ)^((b:ℝ)/↑(4:ℕ))) := by
  obtain ⟨C,hC,h⟩ := Thin.repeated
  refine ⟨C*scale 1, Nat.mul_pos hC (by decide), ?_⟩
  intro s b N H p f μ hH hN hp hu hf
  have hn := hH.trans hN
  have ha : (H:ℝ)/N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) (by positivity)
  have hc : (C:ℝ)*scale 1/((H:ℝ)/N) ≤ p := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    exact_mod_cast hp
  exact h 1 b p _ (by decide) (by positivity) ha hc hu hf

end PolylogExtractors.Avoid

end

/-! ## The exceptional seeds of a linear read -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

variable {M : ℕ} {g : Word M → ℕ}
variable {Z : Word N →ₗ[𝔽] Word M} {B B' : Submodule 𝔽 (Word M)}

/-- All the nonzero output frequencies must avoid the low cost set. -/
@[expose] def clear (Z : Word N →ₗ[𝔽] Word M) (B : Submodule 𝔽 (Word M))
    (g : Word M → ℕ) (R : Word N →ₗ[𝔽] Word w) : Prop :=
  ∀ a, Flat.transpose R a ∈ tube Z B g 1 → a = 0

/-- If any seed fails, use just one nonzero witness on that seed. -/
theorem avoid : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {N s w k H M p : ℕ}
      {g : Word M → ℕ} {Z : Word N →ₗ[𝔽] Word M} {B B' : Submodule 𝔽 (Word M)}
      {R : Word s → Word N →ₗ[𝔽] Word w},
      Thick.Triangle g → 1 ≤ H → H ≤ N → C*N ≤ p*H → 8*k ≤ N →
      Strong (fun r => R r) k (8*H) → Module.finrank 𝔽 B' ≤ N/4 →
      (tube Z B g (2*p)).card < 2^(N/4) →
      (univ.filter fun r => ¬clear Z (B ⊔ B') g (R r)).card * 2^H ≤ 2^s := by
  obtain ⟨C,hC,h⟩ := repetition
  refine ⟨C,hC,?_⟩
  intro N s w k H M p g Z B B' R hg hH hn hp hk hr hc ht
  let D := univ.filter fun r => ¬clear Z (B ⊔ B') g (R r)
  have hw (r) (hu : r ∈ D) :
      ∃ a, Flat.transpose (R r) a ∈ tube Z (B ⊔ B') g 1 ∧ a ≠ 0 := by
    have hu' := (mem_filter.mp hu).2
    by_contra! h
    exact hu' (fun x hx => h x hx)
  choose! a ha using hw
  by_contra! big
  obtain ⟨b,_,hb,E,hE,z,μ,f,hμ,hs,hf⟩ :=
    piece hr D a (fun r hu => (ha r hu).2) hH (hH.trans hn) big
  have hs' := h hH hn hp hμ hs
  exact ht.not_ge (directions (V := fun r => Flat.transpose (R r) (a r))
    (z := z) hg hE hk hb hc (fun r hr => (ha r hr).1) hf hμ hs')

end PolylogExtractors.Avoid

end

/-! ## Greedy choice of a row space with fresh coordinates -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

private theorem too_many {a : ℕ} (hH : 1 ≤ H) (ha : 2^s < a*2^H) :
    ¬ a*2^(8*H) ≤ 2*2^s := by
  intro hc
  have h := Nat.mul_lt_mul_of_pos_left ha (by decide : 0 < 2)
  apply hc.not_gt
  apply h.trans_le
  rw [mul_left_comm, ← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem reserve {R : Word s → Word N →ₗ[𝔽] Word w}
    (hr : Strong (fun r => R r) k (8*H)) (hH : 1 ≤ H)
    (T : Finset (Word s)) (ht : 2^s < T.card*2^H)
    (D : Submodule 𝔽 (Word N)) (hk : Module.finrank 𝔽 D + 1 + k ≤ N) :
    ∃ r ∈ T, ∀ a, Flat.transpose (R r) a ∈ D → a = 0 := by
  by_contra! hn
  choose! a ha using hn
  let E := (Module.finBasis 𝔽 D).equivFun
  let L := D.subtype.comp E.symm.toLinearMap
  have rep (r) (hu : r ∈ T) :
      ∃ x, Flat.transpose (R r) (a r) = 0 + L x := by
    refine ⟨E ⟨_,(ha r hu).1⟩,?_⟩
    rw [zero_add]
    simp [L]
  choose! f hf using rep
  exact too_many hH ht (coset_count hr T a (fun r hu => (ha r hu).2) L 0 f hf hk)

theorem combine (D : Submodule 𝔽 (Word N)) (A : Word w →ₗ[𝔽] Word N)
    (t : Finset (Word N)) (u : Finset (Word w))
    (ht : ∀ x ∈ t, x ∈ D) (ha : ∀ a, A a ∈ D → a = 0) :
    Set.InjOn (fun p : Word N × Word w => p.1 + A p.2) ↑(t ×ˢ u) := by
  rintro ⟨x,y⟩ hx ⟨z,v⟩ hz he
  change x + A y = z + A v at he
  have hv : A (y-v) ∈ D := by
    have h : A y - A v = z - x :=
      sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (A y)]; exact he)
    rw [map_sub,h]
    exact D.sub_mem (ht z (mem_product.mp hz).1) (ht x (mem_product.mp hx).1)
  have h := sub_eq_zero.mp (ha _ hv)
  rw [h] at he
  exact Prod.ext (add_right_cancel he) h

end PolylogExtractors.Avoid

end

/-! ## Accumulating the scores of independent reads -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

variable {M d : ℕ} {g : Word M → ℕ}
variable {Z : Word N →ₗ[𝔽] Word M} {B : Submodule 𝔽 (Word M)}

theorem stack {R : Word s → Word N →ₗ[𝔽] Word w}
    (hr : Strong (fun r => R r) k (8*H)) (hH : 1 ≤ H) (hg : Thick.Triangle g)
    (T : Finset (Word s)) (ht : 2^s < T.card*2^H)
    (hw : ∀ r ∈ T, 2^(w/4) ≤ (tube (Z.comp (Flat.transpose (R r))) B g d).card)
    (t : ℕ) (htk : t*w+1+k ≤ N) :
    ∃ (D : Submodule 𝔽 (Word N)) (U : Finset (Word N)),
      Module.finrank 𝔽 D ≤ t*w ∧ 2^(t*(w/4)) ≤ U.card ∧
      ∀ x ∈ U, x ∈ D ∧ x ∈ tube Z B g (t*d) := by
  induction t with
  | zero =>
    refine ⟨⊥,{0},by simp,by simp,?_⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨Submodule.zero_mem _, zero hg⟩
  | succ t ih =>
    rw [Nat.succ_mul] at htk
    obtain ⟨D,U,hD,hU,h⟩ := ih (by omega)
    obtain ⟨r,hrT,hi⟩ := reserve hr hH T ht D (by omega)
    let A := Flat.transpose (R r)
    let V := tube (Z.comp A) B g d
    let F (p : Word N × Word w) := p.1 + A p.2
    refine ⟨D ⊔ LinearMap.range A, (U ×ˢ V).image F, ?_, ?_, ?_⟩
    · have ha : Module.finrank 𝔽 (LinearMap.range A) ≤ w := by
        simpa [Word] using A.finrank_range_le
      have hdim := D.finrank_sup_add_finrank_inf_eq (LinearMap.range A)
      rw [Nat.succ_mul]
      omega
    · have hin := combine D A U V (fun x hx => (h x hx).1) hi
      rw [card_image_of_injOn hin, card_product, Nat.succ_mul, pow_add]
      exact Nat.mul_le_mul hU (hw _ hrT)
    · intro x hx
      obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hx
      obtain ⟨hu,hv⟩ := mem_product.mp huv
      refine ⟨Submodule.mem_sup.mpr ⟨u,(h _ hu).1,A v,⟨v,rfl⟩,rfl⟩,?_⟩
      rw [Nat.succ_mul]
      exact pair hg (h _ hu).2 (show A v ∈ tube Z B g d by
        obtain ⟨y,hy,he⟩ := mem.mp hv
        exact mem.mpr ⟨y,hy,he⟩)

end PolylogExtractors.Avoid

end

/-! ## The second guarantee for the longer read -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

variable {M d : ℕ} {g : Word M → ℕ}
variable {Z : Word N →ₗ[𝔽] Word M} {B : Submodule 𝔽 (Word M)}

theorem thin {V : Finset (Word N)}
    (hg : Thick.Triangle g) (hV : ∀ x ∈ V, x ∈ tube Z B g d)
    (hl : ∀ x, g (Z x) ≤ 2*d → x = 0) : V.card ≤ 2^(Module.finrank 𝔽 B) := by
  have h (x) (hx : x ∈ V) : ∃ y : B, g (Z x + y.val) ≤ d := by
    obtain ⟨y,hy,he⟩ := mem.mp (hV x hx)
    exact ⟨⟨y,hy⟩,he⟩
  choose! c hc using h
  have hin : Set.InjOn c V := by
    intro x hx y hy he
    have h' := (hg.2 _ _).trans (Nat.add_le_add (hc x hx) (hc y hy))
    rw [he,add_add_add_comm,ZModModule.add_self,add_zero,← map_add,← two_mul] at h'
    have hv := hl _ h'
    simpa only [add_assoc,ZModModule.add_self,add_zero,zero_add] using congrArg (· + y) hv
  have hi := card_le_card_of_injOn (t := univ) c (fun _ _ => mem_univ _) hin
  rwa [card_univ,Module.card_eq_pow_finrank (K := 𝔽),ZMod.card] at hi

theorem second {R : Word s → Word N →ₗ[𝔽] Word w}
    (hr : Strong (fun r => R r) k (8*H)) (hH : 1 ≤ H) (hg : Thick.Triangle g)
    (t : ℕ) (htk : t*w+1+k ≤ N) (hb : Module.finrank 𝔽 B < t*(w/4))
    (hl : ∀ x, g (Z x) ≤ 2*(t*d) → x = 0) :
    (univ.filter fun r =>
      2^(w/4) ≤ (tube (Z.comp (Flat.transpose (R r))) B g d).card).card * 2^H ≤ 2^s := by
  by_contra! big
  obtain ⟨_,U,_,hc,hs⟩ := stack hr hH hg _ big
    (fun r h => (mem_filter.mp h).2) t htk
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hb).not_ge
    (hc.trans (thin (V := U) (B := B) hg (fun u hu => (hs u hu).2) hl))

end PolylogExtractors.Avoid

end

/-! ## Rounding the number of independent long reads -/

section

namespace PolylogExtractors.Avoid
variable {N k w p q H C : ℕ}

theorem dimensions (hw : 1 ≤ w) (hu : 4 ∣ w) (hw' : 80*w ≤ N) (hk : 8*k ≤ N) :
    let t := N/(2*w)
    t*w+1+k ≤ N ∧ N/16 < t*(w/4) ∧ t*w ≤ N := by
  let t := N/(2*w)
  have hm : N%(2*w) < 2*w := Nat.mod_lt _ (by omega)
  have hd := Nat.div_add_mod N (2*w)
  rw [mul_assoc, mul_comm w] at hd
  have hl : 4*(t*(w/4)) = t*w := by
    rw [mul_left_comm, Nat.mul_div_cancel' hu]
  unfold t at hl
  dsimp only
  omega

theorem radius (hH : 1 ≤ H) (hp : C*N = p*H) (hq : C*w = q*H)
    {t : ℕ} (ht : t*w ≤ N) : t*q ≤ p := by
  apply Nat.le_of_mul_le_mul_right _ hH
  rw [mul_assoc,← hq,← hp, mul_left_comm]
  exact Nat.mul_le_mul_left _ ht

end PolylogExtractors.Avoid

end

/-! ## The two conclusions required of the long read -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

variable {M p q : ℕ} {g : Word M → ℕ}
variable {Z : Word N →ₗ[𝔽] Word M} {B : Submodule 𝔽 (Word M)}

/-- Exclude nonzero frequencies of cost ≤ 1 and bound the tube of radius `2q`. -/
@[expose] def good (Z : Word N →ₗ[𝔽] Word M) (B : Submodule 𝔽 (Word M))
    (g : Word M → ℕ) (q : ℕ) (R : Word N →ₗ[𝔽] Word w) : Prop :=
  clear Z B g R ∧ (tube (Z.comp (Flat.transpose R)) B g (2*q)).card < 2^(w/4)

theorem first (hN : 4 ≤ N)
    (hgap : ∀ x, g (Z x) ≤ 4*p → x = 0) :
    (tube Z ⊥ g (2*p)).card < 2^(N/4) := by
  have hs : tube Z ⊥ g (2*p) ⊆ {0} := by
    intro x hx
    obtain ⟨y,hy,he⟩ := mem.mp hx
    rw [show y = 0 from hy,add_zero] at he
    exact mem_singleton.mpr (hgap x (by omega))
  have he := card_le_card hs
  rw [card_singleton] at he
  exact he.trans_lt (Nat.one_lt_two_pow (by omega))

theorem mono {D : Submodule 𝔽 (Word M)} (h : B ≤ D)
    {R : Word N →ₗ[𝔽] Word w} (he : good Z D g q R) : good Z B g q R := by
  have sub {l r : ℕ} {A : Word l →ₗ[𝔽] Word M} : tube A B g r ⊆ tube A D g r := by
    intro x hx
    obtain ⟨a,ha,hg⟩ := mem.mp hx
    exact mem.mpr ⟨a,h ha,hg⟩
  exact ⟨fun x hx => he.1 x (sub hx), (card_le_card sub).trans_lt he.2⟩

/-- The repetition constant can be taken large enough for the short read
and the initial cover at the same time. -/
theorem long (c₀ : ℕ) : ∃ C : ℕ, c₀ ≤ C ∧ 1 ≤ C ∧
    ∀ {N s w k H M p q : ℕ}
      {g : Word M → ℕ} {Z : Word N →ₗ[𝔽] Word M} {B : Submodule 𝔽 (Word M)}
      {R : Word s → Word N →ₗ[𝔽] Word w},
      Thick.Triangle g → 1 ≤ H → H ≤ N → C*N = p*H → C*w = q*H →
      8*k ≤ N → 1 ≤ w → 4 ∣ w → 80*w ≤ N →
      Strong (fun r => R r) k (8*H) → Module.finrank 𝔽 B ≤ N/16 →
      (∀ x, g (Z x) ≤ 4*p → x = 0) →
      (univ.filter fun r => ¬good Z B g q (R r)).card * 2^H ≤ 2 * 2^s := by
  obtain ⟨C,hC,e⟩ := avoid
  refine ⟨max C c₀,le_max_right _ _,hC.trans (le_max_left _ _),?_⟩
  intro N s w k H M p q g Z B R hg hH hn hp hq hk hw hu hw' hr hb hl
  have h₁ := e hg hH hn ((Nat.mul_le_mul_right _ (le_max_left C c₀)).trans hp.le) hk hr
    (hb.trans (by omega)) (first (by omega) hl)
  rw [bot_sup_eq] at h₁
  obtain ⟨ht,hb',ht'⟩ := dimensions hw hu hw' hk
  have hm := radius hH hp hq ht'
  have h₂ := second (Z := Z) (B := B) (d := 2*q) hr hH hg _ ht
    (hb.trans_lt hb') (fun x hx => hl x (by
    rw [mul_left_comm (N/(2*w)) 2] at hx
    omega))
  let A := univ.filter fun r => ¬clear Z B g (R r)
  let U := univ.filter fun r =>
    2^(w/4) ≤ (tube (Z.comp (Flat.transpose (R r))) B g (2*q)).card
  have sub : (univ.filter fun r => ¬good Z B g q (R r)) ⊆ A ∪ U := by
    intro r h
    have hh := (mem_filter.mp h).2
    by_cases hc : clear Z B g (R r)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,le_of_not_gt (fun a => hh ⟨hc,a⟩)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hc⟩)
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [add_mul, two_mul (2^s)]
  exact Nat.add_le_add h₁ h₂

end PolylogExtractors.Avoid

end
