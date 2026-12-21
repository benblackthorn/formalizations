module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Card
public import PEThinCoverLift

public section
noncomputable section

/-! # A spread piece with slope adapted to its dimension -/

section

namespace PolylogExtractors.Thick.Thin

open Finset

variable {X : Type} {k t : ℕ}

private theorem dimension {s : Finset X} {a : X → Word k}
    (ha : Set.InjOn a s) (hs : 2 ^ t < s.card) : t < k := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  apply hs.trans_le
  simpa [Word] using card_le_card_of_injOn (t := univ) a (fun _ _ => mem_univ _) ha

private theorem lower_slope [Fintype X] {μ : X → ℝ} {f : X → Word k} {α β : ℝ}
    (h : Spread μ f α) (hle : β ≤ α) : Spread μ f β := by
  intro H w
  have hH : Nat.card H ≤ 2 ^ k := by
    simpa [Word] using Nat.card_le_card_of_injective H.subtype H.subtype_injective
  exact (h H w).trans (Real.rpow_le_rpow_of_exponent_ge
    (div_pos (by exact_mod_cast Nat.card_pos) (by positivity))
    (div_le_one_of_le₀ (by exact_mod_cast hH) (by positivity)) hle)

-- At slope t/k the mass loss in dimension k is at most a factor of 2^t.
private theorem count {s u : Finset X} (hk : 0 < k)
    (h : (2 : ℝ) ^ (-((t : ℝ) / k * k)) * Boxes.wt (fun _ => 1) s ≤
      Boxes.wt (fun _ => 1) u) : s.card ≤ 2 ^ t * u.card := by
  rw [div_mul_cancel₀ _ (by positivity), Real.rpow_neg (by norm_num),
    Real.rpow_natCast, inv_mul_le_iff₀ (by positivity)] at h
  simp [Boxes.wt] at h
  exact_mod_cast h

/-- Each descent more than halves the dimension. Keep one extra block of t bits
    so the final piece still has more than 2^t distinct labels. -/
private theorem descendPiece [Fintype X] (ht : 1 ≤ t) (r : ℕ) (s : Finset X) (a : X → Word k)
    (hk : k ≤ t * 2 ^ r) (hs : 2 ^ (t * (r + 1)) < s.card) (ha : Set.InjOn a s) :
    ∃ b : ℕ, t ≤ b ∧ b ≤ k ∧
      ∃ E : Word b →ₗ[ZMod 2] Word k, Function.Injective E ∧
      ∃ (z : Word k) (μ : X → ℝ) (f : X → Word b),
        Source μ 0 ∧ Spread μ f ((t : ℝ) / (2 * b)) ∧
        ∀ x, 0 < μ x → x ∈ s ∧ a x = z + E (f x) := by
  have hdim := dimension ha hs
  induction r generalizing k s with
  | zero =>
    rw [pow_zero, mul_one] at hk
    simp only [zero_add, mul_one] at hdim
    omega
  | succ r ih =>
    have hk₀ := Nat.zero_lt_of_lt hdim
    have hw : 0 < Boxes.wt (fun _ => 1) s := by
      simpa [Boxes.wt] using Nat.zero_lt_of_lt hs
    obtain ⟨u, hus, hl, b, hbk, E, hE, z, f, hf, hspread⟩ :=
      Boxes.piece a le_rfl (show 0 < (t : ℝ) / k by positivity) (fun _ => zero_le_one) hw
    have hu : 2 ^ (t * (r + 1)) < u.card := by
      rw [Nat.mul_succ t (r + 1), add_comm _ t, pow_add] at hs
      exact Nat.lt_of_mul_lt_mul_left (hs.trans_le (count hk₀ hl))
    have hi : Set.InjOn f u := by
      intro x hx y hy hxy
      apply ha (hus hx) (hus hy)
      rw [hf x hx, hf y hy, hxy]
    have hb := dimension hi hu
    by_cases h : k ≤ 2 * b
    · have htb := (Nat.le_mul_of_pos_right t (Nat.succ_pos r)).trans hb.le
      refine ⟨b, htb, hbk, E, hE, z, Boxes.cond (fun _ => 1) u, f,
        Boxes.is_source (fun _ => zero_le_one) ((mul_pos (by positivity) hw).trans_le hl),
        lower_slope hspread ?_, ?_⟩
      · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast h)
      · intro x hx
        have hxu : x ∈ u := by
          by_contra hn
          simp [Boxes.cond, hn] at hx
        exact ⟨hus hxu, hf x hxu⟩
    · rw [pow_succ, ← mul_assoc] at hk
      obtain ⟨c, htc, hcb, D, hD, w, μ, g, hμ, hg, hsupport⟩ :=
        ih u f (by omega) hu hi hb
      refine ⟨c, htc, hcb.trans hbk, E.comp D, hE.comp hD, z + E w, μ, g, hμ, hg, ?_⟩
      intro x hx
      obtain ⟨hxu, hfx⟩ := hsupport x hx
      refine ⟨hus hxu, ?_⟩
      rw [hf x hxu, hfx, map_add, ← add_assoc, LinearMap.comp_apply]

/-- The number of descents is logarithmic in the ratio of the
dimension to the prescribed loss, rather than the dimension itself. -/
theorem piece {m J R t : ℕ} (s : Finset (Word m)) (hm : m ≤ J*R) (ht : 1 ≤ t)
    (hlo : 16*t*scale J ≤ R) (hhi : R ≤ 32*t*scale J)
    (hs : 2^(R/2) < s.card) :
    ∃ b : ℕ, t ≤ b ∧ b ≤ m ∧
      ∃ E : Word b →ₗ[ZMod 2] Word m, Function.Injective E ∧
      ∃ (z : Word m) (μ : Word m → ℝ) (f : Word m → Word b),
        Source μ 0 ∧ Spread μ f ((t : ℝ) / (2*b)) ∧
        ∀ x, 0 < μ x → x ∈ s ∧ x = z + E (f x) := by
  have hj : 32*J ≤ 2^scale J := by
    rw [scale, pow_add]
    exact (show 32*J ≤ 2^20*(2*J) by omega).trans
      (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
  refine descendPiece ht (2*scale J) s id ?_ ?_ (Set.injOn_id _)
  · calc
      m ≤ J*(32*t*scale J) := hm.trans (Nat.mul_le_mul_left _ hhi)
      _ = t*(32*J*scale J) := by ring
      _ ≤ t*(2^scale J*2^scale J) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hj (Nat.lt_two_pow_self).le)
      _ = _ := by rw [← pow_add, two_mul]
  · apply lt_of_le_of_lt _ hs
    apply Nat.pow_le_pow_right (by decide)
    have h : 1 ≤ scale J := by unfold scale; omega
    have h' := Nat.le_mul_of_pos_right t h
    rw [mul_assoc] at hlo
    rw [mul_add, mul_one, ← mul_assoc, mul_comm t 2, mul_assoc]
    omega

end PolylogExtractors.Thick.Thin

end

/-! ## Iteration with a partially filled kernel -/

section

open Classical Finset
namespace PolylogExtractors.Thick.Thin

/-- A small image and a large set of cheap vectors in the kernel. -/
theorem descend : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {N J R r : ℕ}, 1 ≤ J → 32 * scale J ≤ R → N ≤ J*R →
    ∀ (g : Word N → ℕ), Triangle g → ∀ (T : Finset (Word N)),
    (∀ x ∈ T, g x ≤ r) →
    ∃ (m : ℕ) (D : Word N →ₗ[ZMod 2] Word m) (A : Finset (Word N)),
      m ≤ N ∧ Function.Surjective D ∧ (T.image D).card ≤ 2^(R/2) ∧
      (2:ℝ)^(N-m) ≤ (A.card:ℝ)*2^((↑(N-m:ℕ):ℝ)/↑(4*J:ℕ)) ∧
      ∀ x ∈ A, D x = 0 ∧ g x * R ≤ C * scale J ^ 2 * N * r := by
  obtain ⟨C, hC, hdensity⟩ := repeated
  refine ⟨256 * C, by omega, ?_⟩
  intro N J R r hJ hR hN g hg T hT
  let t := R / (16 * scale J)
  obtain ⟨ht, hlo, hhi⟩ := threshold_bounds hR
  have start : ∃ (m : ℕ) (D : Word N →ₗ[ZMod 2] Word m) (n : ℕ) (A : Finset (Word N)),
      m ≤ N ∧ Function.Surjective D ∧
      (2:ℝ)^(N-m) ≤ (A.card:ℝ)*2^((↑(N-m:ℕ):ℝ)/↑(4*J:ℕ)) ∧
      (∀ x ∈ A, D x = 0 ∧ g x ≤ n) ∧
      n*t ≤ 8*C*scale J*(N-m)*r := by
    refine ⟨N, LinearMap.id, 0, {0}, le_rfl, Function.surjective_id, by simp, ?_, by simp⟩
    simp [hg.1]
  obtain ⟨m, D, n, A, hm, hD, hv, hA, hn⟩ := start
  induction m using Nat.strong_induction_on generalizing n A with
  | ind m ih =>
    by_cases hs : (T.image D).card ≤ 2^(R/2)
    · refine ⟨m, D, A, hm, hD, hs, hv, ?_⟩
      intro x hx
      exact ⟨(hA x hx).1, cost_mul_rank_le hhi
        ((Nat.mul_le_mul_right _ (hA x hx).2).trans (hn.trans
          (Nat.mul_le_mul_right r (Nat.mul_le_mul_left _ (Nat.sub_le N m)))))⟩
    obtain ⟨b, htb, hbm, E, hE, z, μ, a, hμ, ha, hsupp⟩ :=
      piece (T.image D) (hm.trans hN) ht hlo hhi (lt_of_not_ge hs)
    have hb : 1 ≤ b := ht.trans htb
    obtain ⟨p, hmin, hp⟩ := exists_density_budget (N := J) hC ht htb
    have hα : (t : ℝ) / (2 * b) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (show t ≤ 2 * b by omega)) (by positivity)
    have hsum := hdensity J b p ((t : ℝ) / (2 * b)) hJ (by positivity) hα hmin hμ ha
    obtain ⟨Y, d, f, hY, hf⟩ := lifts hg hT hμ hsupp hsum
    obtain ⟨Q, hQ, hzero⟩ := quotient E hE
    obtain ⟨A',hv',hA'⟩ := combine hg hm hbm hE hzero hv hA hY hf
    exact ih (m - b) (by omega) (Q.comp D) (n + 2*p*r) A'
      ((Nat.sub_le m b).trans hm) (hQ.comp hD) hv' hA' (kernel_budget hbm hm hn hp)

end PolylogExtractors.Thick.Thin

end

/-! ## Keeping a designated subspace while collapsing the covered directions -/

section

open Classical Finset
namespace PolylogExtractors.Thick.Thin

open scoped Pointwise
local notation "𝔽" => ZMod 2

variable {N : ℕ} {A c : Set (Word N)} {H B : Submodule 𝔽 (Word N)}

/-- Use coordinates on `V` to apply the binary quotient construction. -/
private theorem quotient_by_submodule (V : Submodule 𝔽 (Word N)) :
    ∃ (m : ℕ) (D : Word N →ₗ[𝔽] Word m), Function.Surjective D ∧ ∀ x, D x = 0 ↔ x ∈ V := by
  let e := (Module.finBasis 𝔽 V).equivFun.symm
  obtain ⟨D, hD, hker⟩ := Thick.quotient (V.subtype.comp e.toLinearMap)
    (V.subtype_injective.comp e.injective)
  have hr : LinearMap.range e.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr e.surjective
  refine ⟨_, D, hD, fun x => ?_⟩
  rw [hker, ← LinearMap.mem_range, LinearMap.range_comp_of_range_eq_top _ hr,
    Submodule.range_subtype]

/-- A choice of complement multiplies the number of covering cosets by
the size of the intersection with the designated subspace. -/
theorem quotient_cover (hcov : A ⊆ c + (H : Set (Word N))) (B : Submodule 𝔽 (Word N)) :
    ∃ (m : ℕ) (D : Word N →ₗ[𝔽] Word m) (S : Finset (Word m)),
      Function.Surjective D ∧ S.card ≤ c.ncard * (↑(H ⊓ B) : Set (Word N)).ncard ∧
      (∀ x ∈ A, D x ∈ S) ∧ ∀ x ∈ B, D x = 0 → x = 0 := by
  let K := H ⊓ B
  obtain ⟨V, hdisj, hsup⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (show K ≤ H from inf_le_left)
  obtain ⟨m, D, hD, hker⟩ := quotient_by_submodule V
  let T := Set.image2 (fun a u => D (a + u)) c (K : Set (Word N))
  refine ⟨m, D, T.toFinite.toFinset, hD, ?_, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card T]
    exact (Set.ncard_image2_le (f := fun a u => D (a + u)) c.toFinite
      (K : Set (Word N)).toFinite)
  · intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Set.mem_add.mp (hcov hx)
    have h : y ∈ K ⊔ V := hsup.symm ▸ (show y ∈ H from hy)
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
    refine T.toFinite.mem_toFinset.mpr ⟨a, ha, u, hu, ?_⟩
    rw [← add_assoc, map_add D (a + u) v, (hker v).mpr hv, add_zero]
  · intro x hx hd
    have hv := (hker x).mp hd
    have hVH : V ≤ H := le_sup_right.trans hsup.le
    exact Submodule.disjoint_def.mp hdisj x ⟨hVH hv, hx⟩ hv

end PolylogExtractors.Thick.Thin

end

/-! ## Packing the translates of the represented part of the kernel -/

section

open Classical Finset
namespace PolylogExtractors.Thick.Thin

open scoped Pointwise
local notation "𝔽" => ZMod 2

variable {N : ℕ} {A : Set (Word N)} {H B : Submodule 𝔽 (Word N)}

theorem packing (ha : A ⊆ (H : Set (Word N)))
    (hdis : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ B → x = y) :
    A.ncard * (↑(H ⊓ B) : Set (Word N)).ncard ≤ (H : Set (Word N)).ncard := by
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (fun p => p.1 + p.2) ?_ ?_
  · rintro ⟨x,u⟩ hx
    exact H.add_mem (ha hx.1) hx.2.1
  · rintro ⟨x, u⟩ hx ⟨y, v⟩ hy he
    change x + u = y + v at he
    have hxy : x - y = v - u := sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm y v))
    rw [ZModModule.sub_eq_add x y] at hxy
    have h : x = y := hdis x hx.1 y hy.1 (by rw [hxy]; exact B.sub_mem hy.2.2 hx.2.2)
    subst y
    exact Prod.ext rfl (add_left_cancel he)

theorem kernel_size {m : ℕ} {D : Word N →ₗ[𝔽] Word m} (hD : Function.Surjective D) :
    (↑(LinearMap.ker D) : Set (Word N)).ncard = 2^(N-m) := by
  have h := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hD, finrank_top] at h
  have hn : Module.finrank 𝔽 (Word N) = N := by simp [Word]
  have hm : Module.finrank 𝔽 (Word m) = m := by simp [Word]
  have hk : Module.finrank 𝔽 (LinearMap.ker D) = N-m := by omega
  change Nat.card (LinearMap.ker D) = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := 𝔽), ZMod.card, hk]

theorem representatives {m : ℕ} (T : Finset (Word N)) (D : Word N →ₗ[𝔽] Word m) :
    ∃ c : Set (Word N), c.ncard ≤ (T.image D).card ∧
      (T : Set (Word N)) ⊆ c + (↑(LinearMap.ker D) : Set (Word N)) := by
  obtain ⟨f,hf⟩ := section_on_image D T
  refine ⟨↑((T.image D).image f), by rw [Set.ncard_coe_finset]; exact card_image_le, ?_⟩
  intro x hx
  have h : D x ∈ T.image D := mem_image_of_mem D hx
  refine Set.mem_add.mpr ⟨_,mem_image_of_mem f h, x - f (D x),?_, by rw [add_comm, sub_add_cancel]⟩
  exact LinearMap.mem_ker.mpr (by rw [map_sub,(hf _ h).2,sub_self])

end PolylogExtractors.Thick.Thin

end

/-! ## Cost of the exceptional intersection -/

section

open Classical Finset
namespace PolylogExtractors.Thick.Thin

theorem small {N m J R a l : ℕ} (hJ : 1 ≤ J) (hR : 2 ≤ R) (hN : N ≤ J * R)
    (hvol : (2:ℝ)^(N-m) ≤ (a:ℝ) * 2^((↑(N-m:ℕ):ℝ)/↑(4*J:ℕ)))
    (hpack : a * l ≤ 2^(N-m)) : l ≤ 2^(R/2) := by
  have hp : 0 < (a:ℝ) * 2^((↑(N-m:ℕ):ℝ)/↑(4*J:ℕ)) := lt_of_lt_of_le (by positivity) hvol
  have ha : 0 < a := by
    by_contra! hh
    simp [show a = 0 by omega] at hp
  have dim : (↑(N-m:ℕ):ℝ)/↑(4*J:ℕ) ≤ ↑(R/2 : ℕ) := by
    apply (div_le_iff₀ (by positivity : 0 < (↑(4*J:ℕ):ℝ))).mpr
    have h : N-m ≤ R/2*(4*J) := calc
      _ ≤ J*R := (Nat.sub_le N m).trans hN
      _ ≤ J*(4*(R/2)) := Nat.mul_le_mul_left _ (by omega)
      _ = R/2*(4*J) := by ring
    exact_mod_cast h
  have hi : (a:ℝ) * l ≤ (a:ℝ) * ((2:ℝ)^(R/2)) := calc
    _ ≤ (2:ℝ)^(N-m) := by exact_mod_cast hpack
    _ ≤ _ := hvol.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) dim).trans_eq
        (Real.rpow_natCast _ _)) (by positivity))
  exact_mod_cast (le_of_mul_le_mul_left hi (by positivity : (0:ℝ)<a))

theorem cost {C J N R r x : ℕ} (hR : 0 < R) (hN : N ≤ J * R)
    (hx : x * R ≤ C * scale J ^ 2 * N * r) :
    x ≤ C * scale J ^ 2 * J * r := by
  apply Nat.le_of_mul_le_mul_right _ hR
  calc
    x*R ≤ _ := hx
    _ ≤ C * scale J ^ 2 * (J * R) * r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)
    _ = _ := by ring

end PolylogExtractors.Thick.Thin

end

/-! ## A quotient preserving all distinguished frequencies -/

section

open Classical Finset
namespace PolylogExtractors.Thick.Thin

local notation "𝔽" => ZMod 2

/-- The gap for separation depends on the ratio of the dimensions and
not on their absolute size. -/
theorem isolate : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {N J R r : ℕ}, 1 ≤ J → 32 * scale J ≤ R → N ≤ J * R →
    ∀ (g : Word N → ℕ), Thick.Triangle g →
    ∀ B : Submodule 𝔽 (Word N), (∀ ξ ∈ B, ξ ≠ 0 → C * scale J ^ 2 * J * r < g ξ) →
    ∃ (m : ℕ) (D : Word N →ₗ[𝔽] Word m) (S : Finset (Word m)),
      Function.Surjective D ∧ S.card ≤ 2 ^ R ∧
      (∀ ξ, g ξ ≤ r → D ξ ∈ S) ∧ (∀ ξ ∈ B, D ξ = 0 → ξ = 0) := by
  obtain ⟨C, hC, cover⟩ := descend
  refine ⟨C+C, by omega, ?_⟩
  intro N J R r hJ hR hN g hg B gap
  have hpos : 2 ≤ R := by unfold scale at hR; omega
  let T := univ.filter fun x => g x ≤ r
  have ht (x) : x ∈ T ↔ g x ≤ r := by simp [T]
  obtain ⟨m,D,A,_,hD,hT,hvol,ha⟩ := cover hJ hR hN g hg T fun x hx => (ht x).mp hx
  have hc (x) (hx : x ∈ A) : g x ≤ C * scale J ^ 2 * J * r :=
    cost (by omega) hN (ha x hx).2
  have sep (x) (hx : x ∈ (A : Set (Word N))) (y) (hy : y ∈ (A : Set (Word N)))
      (h : x + y ∈ B) : x = y := by
    have hxy : x + y = 0 := by
      by_contra he
      apply (gap _ h he).not_ge
      rw [add_mul, add_mul, add_mul]
      exact (hg.2 x y).trans (add_le_add (hc _ hx) (hc _ hy))
    simpa only [add_assoc, ZModModule.add_self, add_zero, zero_add] using
      congrArg (· + y) hxy
  have hin : (A : Set (Word N)) ⊆ (↑(LinearMap.ker D) : Set (Word N)) :=
    fun x hx => LinearMap.mem_ker.mpr (ha x hx).1
  have hpack := packing hin sep
  rw [Set.ncard_coe_finset, kernel_size hD] at hpack
  have hk := small hJ hpos hN hvol hpack
  obtain ⟨c,hc',hcov⟩ := representatives T D
  obtain ⟨l,F,S,hF,hs,ht',hd⟩ := quotient_cover hcov B
  refine ⟨l,F,S,hF,hs.trans ?_,fun x hx => ht' x ((ht x).mpr hx), hd⟩
  apply (Nat.mul_le_mul (hc'.trans hT) hk).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end PolylogExtractors.Thick.Thin

end
