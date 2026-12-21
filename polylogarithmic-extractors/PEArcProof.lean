module

public import PEContrast
public import PETalkOverlap
import Mathlib.Algebra.CharP.CharAndCard

public section
noncomputable section

/-! # Transcript privacy controls the rate -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {n m a b ℓ : ℕ}

variable {μ : Word m → WordPair n → ℝ} {ε : ℝ}

/-- Perfect decoding separates the supports of two distinct messages
even after fixing the left word. -/
theorem disjoint_rows (hμ : ∀ z, Source (μ z) 0)
    (D : Decoder n m) (ok : ∀ z s, 0 < μ z s → D s = some z)
    {z z' : Word m} (hne : z ≠ z') (x y : Word n)
    (hp : 0 < μ z (x,y)) : μ z' (x,y) = 0 := by
  apply le_antisymm _ ((hμ _).1 _)
  by_contra! hp'
  exact hne (Option.some.inj ((ok z _ hp).symm.trans (ok _ _ hp')))

theorem other (hm : 1 ≤ m) (z : Word m) : ∃ z', z ≠ z' := by
  let u : Word m := fun _ => 1
  have hu : u ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0,hm⟩)
  exact ⟨z + u, fun h => hu (add_left_cancel ((h.symm).trans (add_zero z).symm))⟩

/-- Send a sign and a label of a bits, then one bit in response.
Compare a fixed message with any different one. -/
private theorem per_message
    (signed : ∀ (z z' : Word m) (g : Word n → Word a) (σ : Word n → Bool),
      ∑ x, ∑ j, |gap μ z z' g σ x j| ≤ 4*ε)
    (hμ : ∀ z, Source (μ z) 0) (D : Decoder n m)
    (ok : ∀ z s, 0 < μ z s → D s = some z)
    (hm : 1 ≤ m) (he : 0 ≤ ε) (z : Word m) :
    (∑ x, 6*ε * overlap μ z x * (1 - (4*ε)^2*(1 + occ μ z x / 2^a))) ≤ 4*ε := by
  obtain ⟨z',hz⟩ := other hm z
  calc
    _ ≤ ∑ x, avg (fun g : Word n → Word a => avg fun σ : Word n → Bool =>
        ∑ j, |gap μ z z' g σ x j|) := by
      apply sum_le_sum
      intro x _
      rw [show 6*ε = (3/2)*(4*ε) by ring]
      exact contrast_row_lower a (fun y => μ z (x,y)) (fun y => μ z' (x,y))
        (by positivity) (fun y => (hμ _).1 _) (disjoint_rows hμ D ok hz x)
        (overlap_pos hμ z x) (min_le_left _ _)
    _ ≤ _ := by
      rw [← Avg.sum]
      apply Avg.le
      intro g
      rw [← Avg.sum]
      exact Avg.le (fun σ => signed z z' g σ)

theorem overlap_le (hμ : ∀ z, Source (μ z) 0) (z : Word m) :
    ∑ x, overlap μ z x ≤ 1 :=
  (sum_le_sum fun _ _ => min_le_left _ _).trans (row_total hμ z).le

/-- Choose the message before drawing signs. The expected occupied row
size controls the loss due to collisions. -/
theorem signed_inequality
    (signed : ∀ (z z' : Word m) (g : Word n → Word a) (σ : Word n → Bool),
      ∑ x, ∑ j, |gap μ z z' g σ x j| ≤ 4*ε)
    (mass : ∀ z, 1 - 2*ε ≤ ∑ x, overlap μ z x)
    (hμ : ∀ z, Source (μ z) 0) (D : Decoder n m)
    (ok : ∀ z s, 0 < μ z s → D s = some z)
    (hm : 1 ≤ m) (he : 0 ≤ ε) :
    6*ε * (1 - 2*ε - (4*ε)^2*(1 + 2*beta n m (a+1))) ≤ 4*ε := by
  obtain ⟨z,hz⟩ := Avg.below (fun z => ∑ x, overlap μ z x * occ μ z x)
  have hc : (∑ x, overlap μ z x * occ μ z x) / 2^a ≤ 2*beta n m (a+1) := by
    apply le_trans (div_le_div_of_nonneg_right (hz.trans (occ_bound hμ D ok)) (by positivity))
    unfold beta
    rw [pow_succ]
    apply le_of_eq
    field_simp
  have upper := per_message signed hμ D ok hm he z
  apply le_trans _ upper
  suffices 1 - 2*ε - (4*ε)^2*(1 + 2*beta n m (a+1)) ≤
      ∑ x, overlap μ z x * (1 - (4*ε)^2*(1 + occ μ z x / 2^a)) by
    simpa only [mul_sum, ← mul_assoc] using mul_le_mul_of_nonneg_left this
      (show 0 ≤ 6*ε by positivity)
  have eq (x : Word n) : overlap μ z x * (1 - (4*ε)^2*(1 + occ μ z x / 2^a)) =
      overlap μ z x - (4*ε)^2 * (overlap μ z x + overlap μ z x * occ μ z x / 2^a) := by
    ring
  simp only [eq, sum_sub_distrib, ← mul_sum, sum_add_distrib, ← sum_div]
  exact sub_le_sub (mass z)
    (mul_le_mul_of_nonneg_left (add_le_add (overlap_le hμ z) hc) (sq_nonneg _))

theorem Private.inequality (h : Private μ (a+1) ε)
    (hμ : ∀ z, Source (μ z) 0) (D : Decoder n m)
    (ok : ∀ z s, 0 < μ z s → D s = some z)
    (hm : 1 ≤ m) (he : 0 ≤ ε) :
    6*ε * (1 - 2*ε - (4*ε)^2*(1 + 2*beta n m (a+1))) ≤ 4*ε :=
  signed_inequality h.signed (h.overlap_mass hμ (Nat.succ_pos _)) hμ D ok hm he

end PolylogExtractors.SplitState

end

/-! ## Constants in the transcript bound -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {n m a b ℓ : ℕ}

theorem small_error {p β : ℝ} (hp : 0 < p) (hu : p ≤ 1/16)
    (hs : 6*p * (1 - 2*p - (4*p)^2*(1 + 2*β)) ≤ 4*p) :
    1 < 256*p^2*β := by
  by_contra! hh
  have hq : p^2 ≤ 1/256 := by nlinarith only [hp, hu]
  have key : 4 < 6 * (1 - 2*p - (4*p)^2*(1 + 2*β)) := by
    linarith only [hu,hq,hh]
  linarith only [mul_lt_mul_of_pos_right key hp,hs]

theorem power_bound (he : 1 < 256*(1 / (2:ℝ)^b)^2 * beta n m ℓ) :
    m + ℓ + 2*b ≤ n + 7 := by
  have hpow : (2:ℝ)^(m+ℓ+2*b) < 2^(n+8) := by
    rw [pow_add, pow_add, Nat.mul_comm 2 b, pow_mul, pow_add]
    unfold beta at he
    field_simp at he
    norm_num
    linarith only [he]
  have hlt : m+ℓ+2*b < n+8 := by
    by_contra! hh
    exact hpow.not_ge (pow_le_pow_right₀ (by norm_num) hh)
  omega

theorem powers {β : ℝ} (hb : 1 ≤ b)
    (hh : 1 ≤ 48*β)
    (hc : 1 - 2*(1 / (2:ℝ)^b) ≤ β)
    (hs : 6*(1 / (2:ℝ)^b) * (1 - 2*(1 / (2:ℝ)^b) -
      (4*(1 / (2:ℝ)^b))^2*(1 + 2*β)) ≤ 4*(1 / (2:ℝ)^b)) :
    1 < 256*(1 / (2:ℝ)^b)^2 * β := by
  rcases le_or_gt 4 b with h|h
  · have le := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^4)
      (pow_le_pow_right₀ (by norm_num) h)
    rw [show (2:ℝ)^4 = 16 by norm_num] at le
    exact small_error (by positivity) le hs
  interval_cases b <;> norm_num at hc ⊢ <;> linarith only [hh,hc]

end PolylogExtractors.SplitState

end

/-! ## A converse requiring only privacy of the transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {n m a b ℓ : ℕ}

/-- The strengthened converse, including the single-bit budgets. -/
theorem seven {μ : Word m → WordPair n → ℝ} (hm : 1 ≤ m) (hb : 1 ≤ b)
    (hl : 1 ≤ ℓ) (hn : ℓ ≤ n)
    (hμ : ∀ z, Source (μ z) 0) (D : Decoder n m)
    (ok : ∀ z s, 0 < μ z s → D s = some z)
    (h : Private μ ℓ (1 / (2:ℝ)^b)) : m + ℓ + 2*b ≤ n + 7 := by
  have he : 1 / (2:ℝ)^b ≤ 1/2 := by
    exact one_div_le_one_div_of_le (by norm_num)
      (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb)
  apply power_bound
  apply powers hb (h.half hμ D ok hl hn he) (h.coarse hμ D ok hl hn)
  cases ℓ with
  | zero => omega
  | succ a => exact h.inequality hμ D ok hm (by positivity)

theorem converse : Converse := by
  intro n m ℓ b hm hb hl hn μ D hμ ok h
  exact seven hm hb hl hn hμ D ok h

end PolylogExtractors.SplitState

end

/-! ## Explicit coding for one report and its communication converse -/

section

namespace PolylogExtractors.SplitState

/-- The exponent is shared with the joint seed theorem. -/
theorem oneReport {A : ℕ} (a : 1 ≤ A) (j : JointSeed A) : OneReport A := by
  obtain ⟨kit⟩ := JointCells.kit_of j staggered_reads
  exact ⟨⟨Spec.cost kit,Spec.cost_pos kit,Spec.single a kit⟩,converse⟩

theorem one_report : ∃ A, 1 ≤ A ∧ JointSeed A ∧ OneReport A := by
  obtain ⟨A,a,j⟩ := Headline.seed
  exact ⟨A,a,j,oneReport a j⟩

end PolylogExtractors.SplitState

end

/-! ## The coordinate equations place every slope in the embedded seven-dimensional code -/

section

namespace PolylogExtractors.Arc

open Tower
local notation "𝔽" => ZMod 2

variable {i : ℕ} {L : Type} [Field L]

theorem slope_member_lifts (e : K (i + 2) →+* L) (u : K i) {x : L}
    (hx : slopeMember (2 ^ deg i) (e (alpha (i + 2))) (e (Vertex.embed i 2 u)) x) :
    ∃ y : slopeCode u, e y.val = x := by
  obtain ⟨a, ha, rfl⟩ := hx
  rw [← Tower.card] at ha
  choose v hv using fun j => fixed_lifts (e.comp (Vertex.embed i 2)) (ha j)
  refine ⟨⟨slate u v, slate_mem_slopeCode u v⟩, ?_⟩
  change e (slate u v) = _
  have eq (j : Fin 7) : e (Vertex.embed i 2 (v j)) = a j := hv j
  simp only [slate_apply, map_add, map_sum, map_mul, map_pow, eq]

/-- One common embedding works for both advice values, even in a larger field. -/
theorem slope_codes [Algebra 𝔽 L] {θ z z' : L} (h : slopePair (q i) θ z z') :
    ∃ (e : K (i + 2) →+* L) (u u' : K i), u ≠ u' ∧
      (∀ x, slopeMember (2 ^ deg i) θ z x → ∃ y : slopeCode u, e y.val = x) ∧
      (∀ x, slopeMember (2 ^ deg i) θ z' x → ∃ y : slopeCode u', e y.val = x) := by
  obtain ⟨e, he⟩ := slope_root h
  have hz : z ^ Fintype.card (K i) = z := by rw [Tower.card]; exact h.2.2.1
  have hz' : z' ^ Fintype.card (K i) = z' := by rw [Tower.card]; exact h.2.2.2.1
  obtain ⟨u, hu⟩ := fixed_lifts (e.comp (Vertex.embed i 2)) hz
  obtain ⟨u', hu'⟩ := fixed_lifts (e.comp (Vertex.embed i 2)) hz'
  refine ⟨e, u, u', fun eq => h.2.2.2.2 (hu.symm.trans ((congrArg _ eq).trans hu')), ?_, ?_⟩
  · intro x hx
    apply slope_member_lifts
    rwa [he, ← RingHom.comp_apply, hu]
  · intro x hx
    apply slope_member_lifts
    rwa [he, ← RingHom.comp_apply, hu']

end PolylogExtractors.Arc

end

/-! ## Separation for arbitrary generators and fractional linear maps -/

section

namespace PolylogExtractors

open Tower Arc

/-- Separation at every level of the binary tower. The map is tested only off its pole. -/
theorem Arc.slope_bound {i : ℕ} {F : Type} [Field F] [Fintype F]
    (hF : Fintype.card F = (2 ^ deg i) ^ 9)
    {θ z z' : F} (h : slopePair (q i) θ z z') (m : ℕ)
    (a b c d : F) (det : a * d ≠ b * c) :
    Nat.card {x : F // slopeMember (2 ^ deg i) θ z x ∧
      let t := x ^ (2 ^ m : ℕ)
      c * t + d ≠ 0 ∧ slopeMember (2 ^ deg i) θ z' ((a * t + b) / (c * t + d))} ≤
        9 * (2 ^ deg i) ^ 6 := by
  let _ : CharP F 2 := charP_of_card_eq_prime_pow (hF.trans (pow_mul 2 (deg i) 9).symm)
  let _ := ZMod.algebra F 2
  obtain ⟨e, u, u', hu, lift₁, lift₂⟩ := slope_codes h
  have hc : Fintype.card (K (i + 2)) = Fintype.card F := by
    rw [Tower.card, tower_degree_nine, pow_mul, hF]
  have onto := ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, hc⟩).2
  obtain ⟨a, rfl⟩ := onto a
  obtain ⟨b, rfl⟩ := onto b
  obtain ⟨c, rfl⟩ := onto c
  obtain ⟨d, rfl⟩ := onto d
  let B := {x : F // slopeMember (2 ^ deg i) θ z x ∧
    let t := x ^ (2 ^ m : ℕ)
    e c * t + e d ≠ 0 ∧
      slopeMember (2 ^ deg i) θ z' ((e a * t + e b) / (e c * t + e d))}
  choose x hx using fun p : B => lift₁ _ p.property.1
  choose y hy using fun p : B => lift₂ _ p.property.2.2
  have inj : Function.Injective x := by
    intro p t hpt
    exact Subtype.ext ((hx p).symm.trans ((congrArg (fun v => e v.val) hpt).trans (hx t)))
  have det' : a * d ≠ b * c := fun h' => det (by rw [← map_mul, ← map_mul, h'])
  refine code_fractional_bound hu y inj m det' ?_ ?_
  · intro p hp
    apply p.property.2.1
    rw [← hx p, ← map_pow, ← map_mul, ← map_add, hp, map_zero]
  · intro p
    apply e.injective
    rw [hy, map_div₀, map_add, map_add, map_mul, map_mul, map_pow, hx]

/-- Lemma 5.2. -/
theorem slopeSeparation : SlopeSeparation := by
  intro n p k _ _ _ v Q F _ _ hF θ z z' h m a b c d det
  exact slope_bound (i := Nat.clog 3 (8 * (k + 1))) hF h m a b c d det

end PolylogExtractors

end

/-! ## Alignment for an arbitrary additive map on a binary extension -/

section

namespace PolylogExtractors

open Tower Arc

/-- The generator already identifies the smaller field inside L. No restriction
    on the degree of the remaining extension or on the kernel of T is needed. -/
theorem Arc.graph_bound {i w r : ℕ} {L : Type} [Field L] [Fintype L]
    (hw : Fintype.card L = 2 ^ w) (hr : 1 ≤ r) (hw' : 32 * r ≤ w)
    {θ z z' : L} (h : slopePair (q i) θ z z') (T : (L × L) →+ (L × L)) :
    Nat.card {x : L // slopeMember (2 ^ deg i) θ z x ∧
      ∃ y : L, slopeMember (2 ^ deg i) θ z' y ∧ 2 ^ (w - r) < graphIntersection T x y} ≤
        10 * (2 ^ deg i) ^ 6 := by
  let _ : CharP L 2 := charP_of_card_eq_prime_pow hw
  let _ := ZMod.algebra L 2
  obtain ⟨e, u, u', hu, lift₁, lift₂⟩ := slope_codes h
  let B := {x : L // slopeMember (2 ^ deg i) θ z x ∧
    ∃ y : L, slopeMember (2 ^ deg i) θ z' y ∧ 2 ^ (w - r) < graphIntersection T x y}
  choose v hv using fun p : B => p.property.2
  choose x hx using fun p : B => lift₁ _ p.property.1
  choose y hy using fun p : B => lift₂ _ (hv p).1
  have inj : Function.Injective x := by
    intro p t hpt
    exact Subtype.ext ((hx p).symm.trans ((congrArg (fun s => e s.val) hpt).trans (hx t)))
  have hits (p : B) : 2 ^ (w - r) < graphIntersection T (e (x p).val) (e (y p).val) := by
    rw [hx, hy]
    exact (hv p).2
  refine (graph_code_card hu y inj hw hr hw' hits).trans ?_
  have : 0 < (2 ^ deg i) ^ 6 := Nat.pow_pos (Nat.two_pow_pos _)
  omega

/-- Lemma 5.3. -/
theorem graphAlignment : GraphAlignment := by
  intro n p k _ _ _ v Q w r hr hw _ L _ _ hL θ z z' h T
  exact graph_bound (i := Nat.clog 3 (8 * (k + 1))) hL hr hw h T

end PolylogExtractors

end
