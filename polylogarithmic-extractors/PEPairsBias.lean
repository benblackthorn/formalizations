module

public import Mathlib.Data.List.Forall2
public import Mathlib.FieldTheory.Finiteness
public import PEPairsSpan

public section
noncomputable section

/-! # Probability of dependence under successive independent restrictions -/

section

open Classical

namespace PolylogExtractors.Moore

open Finset

variable {V K : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  [Field K] [Algebra (ZMod 2) K] [Fintype K] {r : ℕ}
  {L : V →ₗ[ZMod 2] K} {S : Submodule (ZMod 2) V}

/-- Translating by the whole image gives the pointwise mass bound. -/
theorem atom (hr : r ≤ Module.finrank (ZMod 2) (S.map L)) (z : K) :
    avg (fun h : S => if L (h : V) = z then (1:ℝ) else 0) ≤ 1 / (2:ℝ)^r := by
  let g (h : S) (y : S.map L) : ℝ := if L (h : V) + y = z then 1 else 0
  have e (y : S.map L) : avg (fun h => g h y) =
      avg (fun h : S => if L (h : V) = z then (1:ℝ) else 0) := by
    obtain ⟨k,hk,he⟩ := y.property
    rw [← Avg.reindex (Equiv.addRight (⟨k,hk⟩ : S))
      (fun h : S => if L (h : V) = z then (1:ℝ) else 0)]
    apply Avg.cong
    intro h
    change _ = if L (h + k : V) = z then (1:ℝ) else 0
    rw [map_add, he]
  have p (h : S) : ∑ y, g h y ≤ 1 := by
    by_cases he : ∃ y : S.map L, L (h : V) + y = z
    · obtain ⟨y,hy⟩ := he
      rw [sum_eq_single y]
      · simp [g,hy]
      · intro t _ ht
        have hn : L (h : V) + t ≠ z := fun he =>
          ht (Subtype.ext (add_left_cancel (he.trans hy.symm)))
        simp [g,hn]
      · simp
    · push Not at he
      simp [g,he]
  have hcard : (2:ℝ)^r ≤ Fintype.card (S.map L) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hr
  calc
    _ = avg (fun y : S.map L => avg (fun h => g h y)) := by simp only [e, Avg.const]
    _ = avg (fun h => avg (g h)) := (Avg.interchange g).symm
    _ ≤ _ := Avg.le fun h =>
      div_le_div₀ (by norm_num) (p h) (by positivity) hcard

theorem chance {hs : List V} (hg : Good L hs)
    (hr : r ≤ Module.finrank (ZMod 2) (S.map L)) :
    avg (fun h : S => if Good L (hs ++ [h.val]) then (0:ℝ) else 1) ≤
      (2:ℝ)^hs.length / 2^r := by
  obtain ⟨A, _, _, T, hc, ht, hf⟩ := hg
  let g (h : S) (a : A) : ℝ := if L (h : V) = T a then 1 else 0
  calc
    _ ≤ avg (fun h : S => ∑ a, g h a) := by
      apply Avg.mono
      intro h
      have hn (i : A) (_ : i ∈ univ) : 0 ≤ g h i := by unfold g; split <;> norm_num
      split
      · exact sum_nonneg hn
      · rename_i e
        have p : ∃ i, L (h : V) = T i := by
          by_contra! hp
          exact e (good_extend T hc ht hf hp)
        obtain ⟨i,hi⟩ := p
        exact le_trans (by simp [g,hi] : 1 ≤ g h i) (single_le_sum hn (mem_univ i))
    _ = ∑ a, avg (fun h : S => g h a) := Avg.sum univ g
    _ ≤ ∑ _a : A, (1:ℝ) / 2^r := sum_le_sum fun a _ => atom hr (T a)
    _ = _ := by simp [hc, div_eq_mul_inv]

/-- Each direction belongs to its assigned subspace. -/
abbrev Legal (ss : List (Submodule (ZMod 2) V)) (hs : List V) :=
  List.Forall₂ (fun U h => h ∈ U) ss hs

/-- Only paths where a label dependence occurred can contribute. -/
theorem cost (f : V → ZMod 2) (ss : List (Submodule (ZMod 2) V))
    (hs : List V) (hg : Good L hs)
    (hr : ∀ S ∈ ss, r ≤ Module.finrank (ZMod 2) (S.map L))
    (hz : ∀ ts, Legal ss ts → Good L (hs ++ ts) →
      play [LinearMap.ker L] (iter (hs ++ ts) f) = 0) :
    play (ss ++ [LinearMap.ker L]) (iter hs f) ≤
      ((2:ℝ)^(hs.length + ss.length) - 2^hs.length) / 2^r := by
  induction ss generalizing hs with
  | nil =>
    have h := hz [] .nil (by simpa using hg)
    simp only [List.append_nil] at h
    simp [h]
  | cons S ss ih =>
    let t : ℝ := ((2:ℝ)^(hs.length+1+ss.length) - 2^(hs.length+1)) / 2^r
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))) (by positivity)
    rw [List.cons_append, play]
    calc
      _ ≤ avg (fun h : S => (if Good L (hs ++ [h.val]) then (0:ℝ) else 1) + t) := by
        apply Avg.mono
        intro h
        split
        · rename_i hh
          rw [zero_add]
          have k := ih (hs ++ [h.val]) hh (fun U hu => hr U (List.mem_cons_of_mem _ hu))
            (fun ts hts hgood => by
              rw [List.append_assoc, List.singleton_append] at hgood ⊢
              exact hz (h.val :: ts) (.cons h.property hts) hgood)
          rw [iter_append, iter_cons, iter_nil, List.length_append, List.length_singleton] at k
          exact k
        · exact (play_le_one _ _).trans (le_add_of_nonneg_right ht)
      _ ≤ (2:ℝ)^hs.length / 2^r + t := by
        rw [Avg.add, Avg.const]
        exact add_le_add_left (chance hg (hr S (by simp))) _
      _ = _ := by
        unfold t
        rw [List.length_cons, show hs.length + 1 + ss.length =
          hs.length + (ss.length + 1) by omega, pow_succ (2:ℝ) hs.length]
        ring

end PolylogExtractors.Moore

end

/-! ## Reserving direction pairs and restricting them for rivals of degree at least `D` -/

section

open Classical

namespace PolylogExtractors.Moore

variable {V K ι : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [Field K] [Algebra (ZMod 2) K] {D r : ℕ}

/-- An adjacent pair of directions belongs to the indicated subspace. -/
@[expose] def Two (S : Submodule (ZMod 2) V) (ts : List V) : Prop :=
  ∃ (us : List V) (h k : V) (vs : List V), ts = us ++ h :: k :: vs ∧ h ∈ S ∧ k ∈ S

private theorem schedule_aux (L : V →ₗ[ZMod 2] K) (W : ι → Submodule (ZMod 2) V)
    (htop : r ≤ Module.finrank (ZMod 2) (LinearMap.range L))
    (hw : ∀ i, r ≤ Module.finrank (ZMod 2) ((W i).map L)) (is : List ι) (pad : ℕ) :
    ∃ ss : List (Submodule (ZMod 2) V), ss.length = 2 * is.length + pad ∧
      (∀ S ∈ ss, r ≤ Module.finrank (ZMod 2) (S.map L)) ∧
      ∀ ts, Legal ss ts → ∀ i ∈ is, Two (W i) ts := by
  induction is with
  | nil =>
    refine ⟨List.replicate pad ⊤, by simp, ?_, by simp⟩
    intro S hs
    have he : S = ⊤ := (List.mem_replicate.mp hs).2
    rw [he, Submodule.map_top]
    exact htop
  | cons i is ih =>
    obtain ⟨ss,hl,hr,hp⟩ := ih
    refine ⟨W i :: W i :: ss, ?_, ?_, ?_⟩
    · simp only [List.length_cons,hl]
      omega
    · intro S hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | rfl | hs
      · exact hw i
      · exact hw i
      · exact hr S hs
    · intro ts hts j hj
      cases hts with
      | @cons _ h _ _ hh hts =>
        cases hts with
        | @cons _ k _ ts hk hts =>
          rcases List.mem_cons.mp hj with rfl | hj
          · exact ⟨[], h, k, ts, rfl, hh, hk⟩
          · obtain ⟨us, u, v, vs, rfl, hu, hv⟩ := hp ts hts j hj
            exact ⟨h :: k :: us, u, v, vs, rfl, hu, hv⟩

theorem schedule [Fintype ι] (L : V →ₗ[ZMod 2] K) (L' : ι → V →ₗ[ZMod 2] K)
    (deg : ι → ℕ) (hL : r ≤ Module.finrank (ZMod 2) (LinearMap.range L))
    (hhigh : ∀ i, D ≤ deg i → r ≤ Module.finrank (ZMod 2) ((LinearMap.ker (L' i)).map L))
    (hcount : 2 * Fintype.card ι ≤ D) :
    ∃ ss : List (Submodule (ZMod 2) V), ss.length = D ∧
      (∀ S ∈ ss, r ≤ Module.finrank (ZMod 2) (S.map L)) ∧
      ∀ ts, Legal ss ts → ∀ i, D ≤ deg i → Two (LinearMap.ker (L' i)) ts := by
  let W (i : ι) := if D ≤ deg i then LinearMap.ker (L' i) else ⊤
  have hw (i : ι) : r ≤ Module.finrank (ZMod 2) ((W i).map L) := by
    by_cases hi : D ≤ deg i
    · have he : W i = LinearMap.ker (L' i) := by simp [W, hi]
      rw [he]
      exact hhigh i hi
    · have he : W i = ⊤ := by simp [W, hi]
      rw [he, Submodule.map_top]
      exact hL
  obtain ⟨ss, hl, hr, hp⟩ := schedule_aux L W hL hw Finset.univ.toList (D - 2 * Fintype.card ι)
  refine ⟨ss, ?_, hr, ?_⟩
  · rw [hl, Finset.length_toList, Finset.card_univ, Nat.add_sub_of_le hcount]
  · intro ts ht i hi
    simpa [W, hi] using hp ts ht i (by simp)

end PolylogExtractors.Moore

end

/-! ## Cancellation in the final kernel direction -/

section

open Classical

namespace PolylogExtractors.Moore

variable {V K ι : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [Field K] [Algebra (ZMod 2) K] {D : ℕ}

/-- A single component of the binary phase. -/
@[expose] def term (L B : V →ₗ[ZMod 2] K) (l b : K)
    (φ : K →ₗ[ZMod 2] ZMod 2) (d : ℕ) : V → ZMod 2 :=
  fun x => φ ((B x + b) * (L x + l) ^ (2^d - 1 : ℕ))

theorem kill_term (L B : V →ₗ[ZMod 2] K) (l b : K) (φ : K →ₗ[ZMod 2] ZMod 2)
    (d : ℕ) (ts : List V) (h : V) (ht : ts.length = D)
    (hp : D ≤ d → Two (LinearMap.ker L) ts) :
    step h (iter ts (term L B l b φ d)) = 0 := by
  have e : iter (ts ++ [h]) (fun x => (B x + b) * (L x + l) ^ (2^d-1 : ℕ)) = 0 := by
    by_cases hd : D ≤ d
    · obtain ⟨us, u, v, vs, rfl, hu, hv⟩ := hp hd
      rw [List.append_assoc, List.cons_append, List.cons_append]
      exact iter_pair L B l b hu hv _ _ _
    · apply (kills_power L l d).mul_aff B b
      simp only [List.length_append, List.length_singleton]
      omega
  change iter [h] (iter ts (term L B l b φ d)) = 0
  unfold term
  rw [← iter_append, iter_apply φ (map_add φ), e]
  funext x
  simp

theorem keep_term (L B : V →ₗ[ZMod 2] K) (l b : K) (φ : K →ₗ[ZMod 2] ZMod 2)
    (ts : List V) (h : LinearMap.ker L) :
    step (h : V) (iter ts (term L B l b φ D)) =
      fun x => φ (B h * iter ts (fun y => (L y + l) ^ (2^D-1 : ℕ)) x) := by
  unfold term
  rw [← iter_step]
  have e (f : V → K) : step (h : V) (fun x => φ (f x)) = fun x => φ (step (h : V) f x) := by
    funext x
    exact (map_add φ _ _).symm
  rw [e, step_kernel L B l b h.property, iter_apply φ (map_add φ),
    iter_apply (fun z => B h * z) (mul_add (B h))]

theorem keep_only [Fintype ι] (L B : V →ₗ[ZMod 2] K) (l b : K)
    (φ : K →ₗ[ZMod 2] ZMod 2) (L' B' : ι → V →ₗ[ZMod 2] K) (l' b' : ι → K)
    (φ' : ι → K →ₗ[ZMod 2] ZMod 2) (deg : ι → ℕ) (a : V →ₗ[ZMod 2] ZMod 2)
    (c : ZMod 2) (hD : 0 < D) (ts : List V) (ht : ts.length = D)
    (hp : ∀ i, D ≤ deg i → Two (LinearMap.ker (L' i)) ts) (h : LinearMap.ker L) :
    step (h : V) (iter ts (fun x => term L B l b φ D x +
      (∑ i, term (L' i) (B' i) (l' i) (b' i) (φ' i) (deg i) x) + (a x + c))) =
      fun x => φ (B h * iter ts (fun y => (L y + l) ^ (2^D-1 : ℕ)) x) := by
  let f (i : ι) := term (L' i) (B' i) (l' i) (b' i) (φ' i) (deg i)
  have he (i : ι) : iter (ts ++ [h.val]) (f i) = 0 := by
    rw [iter_append, iter_cons, iter_nil]
    exact kill_term _ _ _ _ _ _ _ _ ht (hp i)
  have ha := kills_aff a c (ts ++ [h.val]) (by simp [ht, hD])
  rw [← keep_term L B l b φ ts h]
  have e (g : V → ZMod 2) : step (h : V) (iter ts g) = iter (ts ++ [h.val]) g := by
    rw [iter_append, iter_cons, iter_nil]
  rw [e, e, iter_add, iter_add, iter_sum _ f, ha]
  simp only [he, Pi.zero_apply, Finset.sum_const_zero, add_zero]

variable [Fintype V]

/-- Every nonzero field multiplier permits a translation that flips the sign. -/
theorem cancel (L B : V →ₗ[ZMod 2] K) (φ : K →ₗ[ZMod 2] ZMod 2)
    (hφ : φ ≠ 0) (hB : Function.Surjective (B.domRestrict (LinearMap.ker L)))
    {u : K} (hu : u ≠ 0) :
    avg (fun h : LinearMap.ker L => Bit.phase (φ (B h * u))) = 0 := by
  have hz : ∃ z, φ z ≠ 0 := by
    by_contra! h
    exact hφ (LinearMap.ext h)
  obtain ⟨z,hz⟩ := hz
  obtain ⟨k,hk⟩ := hB (z/u)
  change B k = z/u at hk
  let g (h : LinearMap.ker L) := Bit.phase (φ (B h * u))
  have tr (h : LinearMap.ker L) : g (h + k) = g h * (-1) := by
    unfold g
    rw [Submodule.coe_add, map_add, hk, add_mul, div_mul_cancel₀ _ hu, map_add, ← Bit.product]
    simp [Bit.phase, sign, hz]
  have ha : avg g = avg g * (-1) := by
    rw [← Avg.mulc]
    exact (Avg.reindex (Equiv.addRight k) g).symm.trans (Avg.cong tr)
  change avg g = 0
  linarith

theorem last [Fintype ι] (L B : V →ₗ[ZMod 2] K) (l b : K)
    (φ : K →ₗ[ZMod 2] ZMod 2) (L' B' : ι → V →ₗ[ZMod 2] K) (l' b' : ι → K)
    (φ' : ι → K →ₗ[ZMod 2] ZMod 2) (deg : ι → ℕ) (a : V →ₗ[ZMod 2] ZMod 2)
    (c : ZMod 2) (hφ : φ ≠ 0) (hB : Function.Surjective (B.domRestrict (LinearMap.ker L)))
    (hD : 0 < D) (ts : List V) (ht : ts.length = D) (hg : Good L ts)
    (hp : ∀ i, D ≤ deg i → Two (LinearMap.ker (L' i)) ts) :
    play [LinearMap.ker L] (iter ts (fun x => term L B l b φ D x +
      (∑ i, term (L' i) (B' i) (l' i) (b' i) (φ' i) (deg i) x) + (a x + c))) = 0 := by
  simp only [play, keep_only L B l b φ L' B' l' b' φ' deg a c hD ts ht hp, mean]
  rw [Avg.interchange]
  apply Eq.trans _ (Avg.czero (X := V))
  apply Avg.cong
  intro x
  have hu := hg.power_ne l x
  rw [ht] at hu
  exact cancel L B φ hφ hB hu

end PolylogExtractors.Moore

end

/-! ## Bias of a selected Moore component with competing labels -/

section

open Classical

namespace PolylogExtractors.Moore

variable {D r G : ℕ}

private theorem root_bound {m : ℝ} (hr : 2^(D+1)*G + D ≤ r)
    (h : m ^ (2^(D+1) : ℕ) ≤ ((2:ℝ)^D - 1) / 2^r) :
    |m| ≤ 1 / (2:ℝ)^G := by
  have he : Even (2^(D+1) : ℕ) := ⟨2^D, by rw [pow_succ, mul_two]⟩
  apply le_of_pow_le_pow_left₀ (n := 2^(D+1)) (by positivity) (by positivity)
  rw [he.pow_abs, div_pow, one_pow, ← pow_mul]
  apply h.trans
  apply (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  rw [Nat.mul_comm G, Nat.add_comm]
  exact hr

variable {V K ι : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  [Field K] [Algebra (ZMod 2) K] [Fintype K] [Fintype ι]

/-- The label has rank at least r in each prescribed direction space.
The selected coefficient is surjective on the kernel of its label.
An arbitrary affine bit and rival components with unrestricted coefficients are allowed. -/
theorem bias (L B : V →ₗ[ZMod 2] K) (l b : K) (φ : K →ₗ[ZMod 2] ZMod 2)
    (L' B' : ι → V →ₗ[ZMod 2] K) (l' b' : ι → K) (φ' : ι → K →ₗ[ZMod 2] ZMod 2)
    (deg : ι → ℕ) (a : V →ₗ[ZMod 2] ZMod 2) (c : ZMod 2)
    (hφ : φ ≠ 0) (hB : Function.Surjective (B.domRestrict (LinearMap.ker L)))
    (hL : r ≤ Module.finrank (ZMod 2) (LinearMap.range L))
    (hhigh : ∀ i, D ≤ deg i → r ≤ Module.finrank (ZMod 2) ((LinearMap.ker (L' i)).map L))
    (hcount : 2 * Fintype.card ι ≤ D) (hD : 0 < D) (hr : 2^(D+1)*G+D ≤ r) :
    |avg fun x => sign (φ ((B x + b) * (L x + l) ^ (2 ^ D - 1 : ℕ)) +
      (∑ i, φ' i ((B' i x + b' i) * (L' i x + l' i) ^ (2 ^ deg i - 1 : ℕ))) +
      (a x + c) = 0)| ≤ 1 / (2:ℝ)^G := by
  let f (x : V) := term L B l b φ D x +
    (∑ i, term (L' i) (B' i) (l' i) (b' i) (φ' i) (deg i) x) + (a x + c)
  obtain ⟨ss, hl, hs, hp⟩ := schedule L L' deg hL hhigh hcount
  have hz (ts : List V) (ht : Legal ss ts) (hg : Good L ([] ++ ts)) :
      play [LinearMap.ker L] (iter ([] ++ ts) f) = 0 :=
    last L B l b φ L' B' l' b' φ' deg a c hφ hB hD ts (ht.length_eq.symm.trans hl)
      hg (hp ts ht)
  have hc := cost f ss [] (good_nil L) hs hz
  have hm := (mean_pow_le _ f).trans hc
  change |mean f| ≤ _
  apply root_bound hr
  simpa only [List.length_append, List.length_singleton, hl, List.length_nil, zero_add,
    pow_zero] using hm

end PolylogExtractors.Moore

end
