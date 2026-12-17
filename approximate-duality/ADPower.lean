module

public import ADGrowth
public import ADCharacters
public import ADDescent
public import ADProduct

/-! # Independent powers give orthogonal pieces

In Section 5.2 (the case `0 < h < 1` of Theorem 1.2) the large-bias case is applied to `N`
independent copies of both laws with the product pairing, where `N h ≥ 1`. The bias of the
copies is the `N`-th power of the original bias, and the product groups have log size `N n`,
so the loss there is `N L` with `L = q^C √(n h)`.

The two cosets found there have orthogonal direction groups `H ≤ G^N` and `K ≤ D^N`. We
filter `H` from the first entry on: the possible first entries, then the rest of the entries
of elements with first entry zero. We filter `K` in the opposite order: the possible first
entries of elements supported on the first entry, then the projection to the remaining
entries. At each step the two pieces are orthogonal, and the coset masses of the product laws
are at most the products of the largest coset masses along the way. Hence some step retains
at least the `N`-th root `2^{-2L}` of the product mass `2^{-2NL}`. -/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators
open Classical

section Pairing

variable {G D : Type} [AddCommGroup G] [AddCommGroup D] {e : G → D → ℂ}

/-- The product pairing `(x, y) ↦ ∏ᵢ e(xᵢ, yᵢ)` of a perfect pairing is perfect. -/
theorem perfect.pi (he : perfect e) (N : ℕ) :
    perfect (fun (x : Fin N → G) (y : Fin N → D) => ∏ i, e (x i) (y i)) := by
  refine ⟨fun x y => ?_, fun x x' y => ?_, fun x y y' => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · simp only [norm_prod, he.norm_eq, Finset.prod_const_one]
  · simp only [Pi.add_apply, he.add_left, Finset.prod_mul_distrib]
  · simp only [Pi.add_apply, he.add_right, Finset.prod_mul_distrib]
  · funext i
    refine he.2.2.2.1 (x i) fun b => ?_
    have hxi : ∏ j, e (x j) ((Pi.single i b : Fin N → D) j) = 1 := hx (Pi.single i b)
    rw [Fintype.prod_eq_single i] at hxi
    · simpa using hxi
    · intro j hj
      simp [Pi.single_eq_of_ne hj, he.zero_right]
  · funext i
    refine he.2.2.2.2 (y i) fun a => ?_
    have hyi : ∏ j, e ((Pi.single i a : Fin N → G) j) (y j) = 1 := hy (Pi.single i a)
    rw [Fintype.prod_eq_single i] at hyi
    · simpa using hyi
    · intro j hj
      simp [Pi.single_eq_of_ne hj, he.zero_left]

/-- In a constant product of cosets for a perfect pairing the two direction groups are
orthogonal. -/
theorem perfect.orthogonal_of_constant (he : perfect e) {H : AddSubgroup G}
    {K : AddSubgroup D} {x : G} {y : D} (hc : ∀ z w, z - x ∈ H → w - y ∈ K → e z w = e x y) :
    ∀ u ∈ H, ∀ v ∈ K, e u v = 1 := by
  intro u hu v hv
  have h1 := hc (x + u) (y + v) (by simpa using hu) (by simpa using hv)
  have h2 := hc (x + u) y (by simpa using hu) (by simp)
  have h3 := hc x (y + v) (by simp) (by simpa using hv)
  rw [he.add_left] at h2
  rw [he.add_right] at h3
  rw [he.add_add] at h1
  have hne := he.ne_zero x y
  have huy : e u y = 1 := mul_left_cancel₀ hne (h2.trans (mul_one _).symm)
  have hxv : e x v = 1 := mul_left_cancel₀ hne (h3.trans (mul_one _).symm)
  rw [huy, hxv, mul_one, mul_one] at h1
  exact mul_left_cancel₀ hne (h1.trans (mul_one _).symm)

end Pairing

section Tuples

variable {G : Type} [AddCommGroup G]

/-- The last `N` entries of a tuple, as an additive map. -/
private def tailHom (N : ℕ) : (Fin (N + 1) → G) →+ (Fin N → G) :=
  AddMonoidHom.mk' (fun x => Fin.tail x) fun _ _ => rfl

/-- Prepending a zero entry to a tuple, as an additive map. -/
private def consZeroHom (N : ℕ) : (Fin N → G) →+ (Fin (N + 1) → G) :=
  AddMonoidHom.mk' (fun t => Fin.cons 0 t) fun a b => by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

end Tuples

section Powers

variable {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]

omit [AddCommGroup G] [AddCommGroup D] in
/-- The bias of the product laws under the product pairing is the `N`-th power of the
bias. -/
theorem bias_piLaw (p : Law G) (r : Law D) (e : G → D → ℂ) (N : ℕ) :
    ∑ x : Fin N → G, ∑ y : Fin N → D,
        ((piLaw p N).mass x : ℂ) * (piLaw r N).mass y * ∏ i, e (x i) (y i) =
      (∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * e x y) ^ N := by
  have hterm : ∀ (x : Fin N → G) (y : Fin N → D),
      ((piLaw p N).mass x : ℂ) * (piLaw r N).mass y * ∏ i, e (x i) (y i) =
        ∏ i, ((p.mass (x i) : ℂ) * r.mass (y i) * e (x i) (y i)) := by
    intro x y
    simp only [piLaw_mass, Complex.ofReal_prod, Finset.prod_mul_distrib]
  simp_rw [hterm]
  calc ∑ x : Fin N → G, ∑ y : Fin N → D, ∏ i, ((p.mass (x i) : ℂ) * r.mass (y i) * e (x i) (y i))
      = ∑ x : Fin N → G, ∏ i, ∑ b, ((p.mass (x i) : ℂ) * r.mass b * e (x i) b) :=
        Finset.sum_congr rfl fun x _ =>
          (Fintype.prod_sum fun i b => (p.mass (x i) : ℂ) * r.mass b * e (x i) b).symm
    _ = ∏ _i : Fin N, ∑ a, ∑ b, ((p.mass a : ℂ) * r.mass b * e a b) :=
        (Fintype.prod_sum fun _ a => ∑ b, (p.mass a : ℂ) * r.mass b * e a b).symm
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [AddCommGroup G] in
/-- A sum over `G^{N+1}` splits into the first entry and the remaining entries. -/
private theorem sum_cons {M : Type} [AddCommMonoid M] (N : ℕ) (F : (Fin (N + 1) → G) → M) :
    ∑ z, F z = ∑ a, ∑ t : Fin N → G, F (Fin.cons a t) := by
  have h : ∑ w : G × (Fin N → G), F (Fin.cons w.1 w.2) = ∑ z, F z :=
    Fintype.sum_equiv (Fin.consEquiv fun _ => G) _ _ fun _ => rfl
  rw [← h, Fintype.sum_prod_type]

omit [AddCommGroup G] in
/-- The product law at a tuple with a given first entry. -/
private theorem piLaw_cons (p : Law G) (N : ℕ) (a : G) (t : Fin N → G) :
    (piLaw p (N + 1)).mass (Fin.cons a t) = p.mass a * (piLaw p N).mass t := by
  simp only [piLaw_mass, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- On a subsingleton group every coset carries all the mass. -/
private theorem cosetMass_of_subsingleton [Subsingleton G] (p : Law G) (H : AddSubgroup G)
    (x : G) : cosetMass p H x = 1 := by
  unfold cosetMass
  rw [← p.total]
  refine Finset.sum_congr rfl fun z _ => ite_eq_left ?_
  rw [Subsingleton.elim (z - x) 0]
  exact H.zero_mem

/-- Splitting a coset of `G^{N+1}` from the first entry: the possible first entries form a
coset of the projection to the first entry, and given the first entry the remaining entries
lie in a coset of the part of the subgroup with first entry zero. -/
private theorem cosetMass_succ_le_head (p : Law G) (N : ℕ)
    (H : AddSubgroup (Fin (N + 1) → G)) (x : Fin (N + 1) → G) :
    ∃ c, cosetMass (piLaw p (N + 1)) H x ≤
      cosetMass p (H.map (Pi.evalAddMonoidHom (fun _ : Fin (N + 1) => G) 0)) (x 0) *
        cosetMass (piLaw p N) (H.comap (consZeroHom N)) c := by
  set U := H.map (Pi.evalAddMonoidHom (fun _ : Fin (N + 1) => G) 0)
  set H' := H.comap (consZeroHom (G := G) N) with hH'
  obtain ⟨c, hc⟩ := Finite.exists_max (cosetMass (piLaw p N) H')
  refine ⟨c, ?_⟩
  have hexp : cosetMass (piLaw p (N + 1)) H x =
      ∑ a, p.mass a * ∑ t, if Fin.cons a t - x ∈ H then (piLaw p N).mass t else 0 := by
    rw [cosetMass, sum_cons]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [piLaw_cons]
    split_ifs <;> simp
  have hUx : cosetMass p U (x 0) = ∑ a, if a - x 0 ∈ U then p.mass a else 0 := rfl
  rw [hexp, hUx, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a - x 0 ∈ U
  · rw [ite_eq_left ha]
    obtain ⟨u, hu, hu0⟩ := AddSubgroup.mem_map.mp ha
    rw [Pi.evalAddMonoidHom_apply] at hu0
    refine mul_le_mul_of_nonneg_left
      (le_trans (le_of_eq ?_) (hc (Fin.tail x + Fin.tail u))) (p.nonneg a)
    show _ = ∑ t, if t - (Fin.tail x + Fin.tail u) ∈ H' then (piLaw p N).mass t else 0
    refine Finset.sum_congr rfl fun t _ => if_congr ?_ rfl rfl
    rw [← H.add_mem_cancel_right (H.neg_mem hu), hH', AddSubgroup.mem_comap]
    have hid : Fin.cons a t - x + -u = consZeroHom N (t - (Fin.tail x + Fin.tail u)) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [consZeroHom, hu0]
      · simp [consZeroHom, Fin.tail]
        abel
    rw [hid]
  · rw [ite_eq_right ha, zero_mul,
      Finset.sum_eq_zero fun t _ => ite_eq_right fun ht =>
        ha (AddSubgroup.mem_map.mpr ⟨_, ht, by simp⟩),
      mul_zero]

/-- Splitting a coset of `D^{N+1}` in the opposite order: the remaining entries form a coset
of the projection to the remaining entries, and given them the first entry lies in a coset of
the part of the subgroup supported on the first entry. -/
private theorem cosetMass_succ_le_tail (r : Law D) (N : ℕ)
    (K : AddSubgroup (Fin (N + 1) → D)) (y : Fin (N + 1) → D) :
    ∃ d, cosetMass (piLaw r (N + 1)) K y ≤
      cosetMass r (K.comap (AddMonoidHom.single (fun _ : Fin (N + 1) => D) 0)) d *
        cosetMass (piLaw r N) (K.map (tailHom N)) (Fin.tail y) := by
  set V := K.comap (AddMonoidHom.single (fun _ : Fin (N + 1) => D) 0) with hV
  set K' := K.map (tailHom (G := D) N)
  obtain ⟨d, hd⟩ := Finite.exists_max (cosetMass r V)
  refine ⟨d, ?_⟩
  have hexp : cosetMass (piLaw r (N + 1)) K y =
      ∑ s, (piLaw r N).mass s * ∑ b, if Fin.cons b s - y ∈ K then r.mass b else 0 := by
    rw [cosetMass, sum_cons, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [piLaw_cons]
    split_ifs <;> ring
  have hK'y : cosetMass (piLaw r N) K' (Fin.tail y) =
      ∑ s, if s - Fin.tail y ∈ K' then (piLaw r N).mass s else 0 := rfl
  rw [hexp, hK'y, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : s - Fin.tail y ∈ K'
  · rw [ite_eq_left hs, mul_comm (cosetMass r V d)]
    obtain ⟨v, hv, hvs⟩ := AddSubgroup.mem_map.mp hs
    refine mul_le_mul_of_nonneg_left
      (le_trans (le_of_eq ?_) (hd (y 0 + v 0))) ((piLaw r N).nonneg s)
    show _ = ∑ b, if b - (y 0 + v 0) ∈ V then r.mass b else 0
    refine Finset.sum_congr rfl fun b _ => if_congr ?_ rfl rfl
    rw [← K.add_mem_cancel_right (K.neg_mem hv), hV, AddSubgroup.mem_comap]
    have hid : Fin.cons b s - y + -v =
        AddMonoidHom.single (fun _ : Fin (N + 1) => D) 0 (b - (y 0 + v 0)) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
        abel
      · have hvi : v i.succ = s i - y i.succ := congrFun hvs i
        simp [hvi]
    rw [hid]
  · rw [ite_eq_right hs, mul_zero,
      Finset.sum_eq_zero fun b _ => ite_eq_right fun hb =>
        hs (AddSubgroup.mem_map.mpr ⟨_, hb, by
          change Fin.tail (Fin.cons b s - y) = s - Fin.tail y
          funext i
          simp [Fin.tail]⟩),
      mul_zero]

/-- **Opposite filtrations.** Let `β` bound the product of coset masses over all pairs of
orthogonal subgroups of `G` and `D`. If `H ≤ G^N` and `K ≤ D^N` are orthogonal for the
product pairing, then the product of any coset masses of the product laws at `H` and `K` is
at most `β ^ N`. -/
theorem cosetMass_piLaw_mul_le_pow {e : G → D → ℂ} (he : perfect e) (p : Law G) (r : Law D)
    {β : ℝ} (hβ : ∀ (U : AddSubgroup G) (V : AddSubgroup D), (∀ u ∈ U, ∀ v ∈ V, e u v = 1) →
      ∀ c d, cosetMass p U c * cosetMass r V d ≤ β)
    (N : ℕ) (H : AddSubgroup (Fin N → G)) (K : AddSubgroup (Fin N → D))
    (hHK : ∀ u ∈ H, ∀ v ∈ K, ∏ i, e (u i) (v i) = 1) (x : Fin N → G) (y : Fin N → D) :
    cosetMass (piLaw p N) H x * cosetMass (piLaw r N) K y ≤ β ^ N := by
  have hβ0 : 0 ≤ β := by
    refine le_trans (mul_nonneg (cosetMass_nonneg p ⊥ 0) (cosetMass_nonneg r ⊥ 0))
      (hβ ⊥ ⊥ ?_ 0 0)
    intro u hu v _
    rw [AddSubgroup.mem_bot.mp hu, he.zero_left]
  induction N with
  | zero => simp only [cosetMass_of_subsingleton, mul_one, pow_zero, le_refl]
  | succ N ih =>
    obtain ⟨c, hc⟩ := cosetMass_succ_le_head p N H x
    obtain ⟨d, hd⟩ := cosetMass_succ_le_tail r N K y
    have hUV : ∀ a ∈ H.map (Pi.evalAddMonoidHom (fun _ : Fin (N + 1) => G) 0),
        ∀ b ∈ K.comap (AddMonoidHom.single (fun _ : Fin (N + 1) => D) 0), e a b = 1 := by
      intro a ha b hb
      obtain ⟨u, hu, rfl⟩ := AddSubgroup.mem_map.mp ha
      have h1 : ∏ j, e (u j) (AddMonoidHom.single (fun _ : Fin (N + 1) => D) 0 b j) = 1 :=
        hHK u hu _ (AddSubgroup.mem_comap.mp hb)
      rw [Fintype.prod_eq_single 0] at h1
      · simpa using h1
      · intro j hj
        simp [Pi.single_eq_of_ne hj, he.zero_right]
    have hHK' : ∀ t ∈ H.comap (consZeroHom N), ∀ s ∈ K.map (tailHom N),
        ∏ i, e (t i) (s i) = 1 := by
      intro t ht s hs
      obtain ⟨v, hv, rfl⟩ := AddSubgroup.mem_map.mp hs
      have h1 := hHK _ (AddSubgroup.mem_comap.mp ht) v hv
      rw [Fin.prod_univ_succ] at h1
      change ∏ i, e (t i) (v i.succ) = 1
      simpa [consZeroHom, he.zero_left] using h1
    have hrest := ih (H.comap (consZeroHom N)) (K.map (tailHom N)) hHK' c (Fin.tail y)
    have hfirst := hβ _ _ hUV (x 0) d
    refine (mul_le_mul hc hd (cosetMass_nonneg _ _ _)
      (mul_nonneg (cosetMass_nonneg _ _ _) (cosetMass_nonneg _ _ _))).trans ?_
    rw [show ∀ a b c d : ℝ, a * b * (c * d) = a * c * (b * d) from fun a b c d => by ring,
      pow_succ']
    exact mul_le_mul hfirst hrest
      (mul_nonneg (cosetMass_nonneg _ _ _) (cosetMass_nonneg _ _ _)) hβ0

/-- Among pairs of orthogonal subgroups with a point on each side, some pair maximizes the
product of the two coset masses. -/
theorem exists_max_orthogonal {e : G → D → ℂ} (he : perfect e) (p : Law G) (r : Law D) :
    ∃ (U : AddSubgroup G) (V : AddSubgroup D) (c : G) (d : D),
      (∀ u ∈ U, ∀ v ∈ V, e u v = 1) ∧
      ∀ (U' : AddSubgroup G) (V' : AddSubgroup D), (∀ u ∈ U', ∀ v ∈ V', e u v = 1) →
        ∀ c' d', cosetMass p U' c' * cosetMass r V' d' ≤ cosetMass p U c * cosetMass r V d := by
  set S : Set (AddSubgroup G × AddSubgroup D × G × D) :=
    {t | ∀ u ∈ t.1, ∀ v ∈ t.2.1, e u v = 1}
  have hne : S.Nonempty := ⟨(⊥, ⊥, 0, 0), fun u hu v _ => by
    rw [AddSubgroup.mem_bot.mp hu, he.zero_left]⟩
  obtain ⟨⟨U, V, c, d⟩, hmem, hmax⟩ := Set.exists_max_image S
    (fun t => cosetMass p t.1 t.2.2.1 * cosetMass r t.2.1 t.2.2.2) (Set.toFinite S) hne
  exact ⟨U, V, c, d, hmem, fun U' V' hUV c' d' => hmax (U', V', c', d') hUV⟩

end Powers

/-- **Independent powers give orthogonal pieces.** Suppose `q` kills `G` and the large-bias
case holds with exponent `C`. For every `h > 0`, an unweighted bias at least `2^{-h}` yields
orthogonal subgroups `H ≤ G` and `K ≤ D` with cosets of product mass at least `2^{-2L}`, where
`L = q^C √(n h)` and `n = log |G|`. Take `N ≥ 1/h` copies, apply the large-bias case to the
product laws and the product pairing, and keep the best step of the opposite filtrations. -/
theorem power_pieces {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]
    {q : ℕ} {C : ℝ} (hl : largeCase q C)
    (kill : ∀ z : G, q • z = 0) {e : G → D → ℂ} (he : perfect e)
    (p : Law G) (r : Law D) {h : ℝ} (hh : 0 < h)
    (hb : (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * e x y‖) :
    orthogonalPieces p r e ((q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h)) := by
  set L := (q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h) with hL
  set N := ⌈1 / h⌉₊
  have hNh : 1 ≤ (N : ℝ) * h := by
    have hceil := Nat.le_ceil (1 / h)
    rwa [div_le_iff₀ hh] at hceil
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, zero_mul] at hNh
    linarith
  have hE := he.pi N
  have killN : ∀ z : Fin N → G, q • z = 0 := fun z => funext fun i => by simp [kill]
  have hbias : (2 : ℝ) ^ (-((N : ℝ) * h)) ≤
      ‖∑ x : Fin N → G, ∑ y : Fin N → D, ((piLaw p N).mass x : ℂ) * (piLaw r N).mass y *
        (fun _ => (1 : ℂ)) x * (fun _ => (1 : ℂ)) y * ∏ i, e (x i) (y i)‖ := by
    simp only [mul_one]
    rw [bias_piLaw, norm_pow, show -((N : ℝ) * h) = -h * N by ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hb N
  obtain ⟨H, K, x, y, hx, hy, hconst⟩ := hl (Fin N → G) (Fin N → D) killN _ hE
    (piLaw p N) (piLaw r N) (fun _ => 1) (fun _ => 1) ((N : ℝ) * h) (fun _ => by simp)
    (fun _ => by simp) hNh hbias
  -- The loss on the product groups is `N L`.
  have hloss : (q : ℝ) ^ C * Real.sqrt (bits (Fintype.card (Fin N → G)) * ((N : ℝ) * h)) =
      N * L := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, bits_pow,
      show (N : ℝ) * bits (Fintype.card G) * ((N : ℝ) * h) =
        (N : ℝ) ^ 2 * (bits (Fintype.card G) * h) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg N), hL]
    ring
  rw [hloss] at hx hy
  have hHK := hE.orthogonal_of_constant hconst
  obtain ⟨U, V, c, d, hUV, hmax⟩ := exists_max_orthogonal he p r
  have hpow := cosetMass_piLaw_mul_le_pow he p r hmax N H K hHK x y
  refine ⟨U, V, c, d, ?_, hUV⟩
  have hβ0 : 0 ≤ cosetMass p U c * cosetMass r V d :=
    mul_nonneg (cosetMass_nonneg _ _ _) (cosetMass_nonneg _ _ _)
  refine le_of_pow_le_pow_left₀ hN0 hβ0 (le_trans ?_ hpow)
  have h2 : ((2 : ℝ) ^ (-(2 * L))) ^ N = 2 ^ (-(N * L)) * 2 ^ (-(N * L)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul hx hy (by positivity) (cosetMass_nonneg _ _ _)

end ApproximateDuality
