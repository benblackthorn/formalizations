module

public import PEArcProofExceptions
public import PESurplusFirst
import PEArcProofSplit

public section
noncomputable section

/-! # Bias of the graph evaluation with an affine disclosure -/

section

open Classical

namespace PolylogExtractors.Cubic

open Finset Tower
open Arc (head headBits)
local notation "𝔽" => ZMod 2

/-- Charge the union of the exceptional heads at unit cost. -/
private theorem average_heads {n t k : ℕ} {ε : ℝ}
    (bad : Fin t → Word n → Prop) (f : Word n → ℝ)
    (few : ∀ i, Nat.card {x // bad i x} ≤ k) (he : 0 ≤ ε)
    (unit : ∀ x, |f x| ≤ 1) (good : ∀ x, (∀ i, ¬ bad i x) → |f x| ≤ ε) :
    |avg f| ≤ ((t * k : ℕ) : ℝ) / 2^n + ε := by
  let D := univ.biUnion fun i => univ.filter (bad i)
  have count : D.card ≤ t * k := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at few
    simpa only [card_univ, Fintype.card_fin] using
      card_biUnion_le_card_mul univ (fun i => univ.filter (bad i)) k (fun i _ => few i)
  have point (x : Word n) : |f x| ≤ (if x ∈ D then 1 else 0) + ε := by
    by_cases hx : x ∈ D
    · rw [ite_eq_left hx]
      exact (unit x).trans (le_add_of_nonneg_right he)
    rw [ite_eq_right hx, zero_add]
    exact good x fun i hi => hx (mem_biUnion.mpr
      ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  refine (Avg.abs_le _).trans ((Avg.mono point).trans ?_)
  have sel : univ.filter (fun x => x ∈ D) = D := by ext; simp
  rw [Avg.add, Avg.const, avg, sum_boole, sel, TV.card_real]
  exact add_le_add_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)) _

/-- Each loss uses at most half the bias allowance. -/
private theorem bias_budget {m t : ℕ} (hm : 16 ≤ m) (ht : t ≤ 1) :
    ((t * (10 * (2^m)^6) : ℕ) : ℝ) / 2^(7*m) + (2:ℝ)^(7*m*t) / 2^(16*m) ≤
      1 / 2^(m/2) := by
  have cost {a c : ℕ} (h : a + (m/2 + 1) ≤ c) :
      (2:ℝ)^a / 2^c ≤ 1 / 2^(m/2 + 1) := by
    rw [div_eq_mul_one_div]
    exact History.Schedule.scaled_fee h
  have count : t * (10 * (2^m)^6) ≤ 2^(6 + m*6) := by
    rw [← Nat.mul_assoc, pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (show t * 10 ≤ 2^6 by omega)
  have first : ((t * (10 * (2^m)^6) : ℕ) : ℝ) ≤ (2:ℝ)^(6 + m*6) := by
    exact_mod_cast count
  have second : 7*m*t + (m/2 + 1) ≤ 16*m := by
    have := Nat.mul_le_mul_left (7*m) ht
    omega
  refine (add_le_add ((div_le_div_of_nonneg_right first (by positivity)).trans
    (cost (c := 7*m) (by omega))) (cost second)).trans_eq ?_
  rw [pow_succ, ← div_div, add_halves]

/-- All heads use the same linear parts. For each rival, exclude every
honest head that could align with even one formal rival slope. -/
private theorem separated_heads {j l w t p : ℕ}
    (X : Word w →ₗ[𝔽] Word l) (Y : Fin t → Word w →ₗ[𝔽] Word l)
    (a : Word p) (b : Fin t → Word p) (hne : ∀ i, b i ≠ a)
    (hp : p ≤ deg j) (hj : 16 ≤ deg j) (ht : t ≤ 1)
    (onto : ∀ m n q : K (big j), ∃ z, data j l 0 (X z) = m ∧
      data j l 1 (X z) = n ∧ data j l 2 (X z) = q)
    (f : Word (headBits j) → ℝ) (unit : ∀ x, |f x| ≤ 1)
    (good : ∀ x, (∀ i y, radius j ≤ Six.left ((graph j l (slope j a x)).comp X)
      ((graph j l (slope j (b i) y)).comp (Y i))) →
      |f x| ≤ (2:ℝ)^(headBits j*t) / 2^precision j) :
    |avg f| ≤ 1 / (2:ℝ)^(deg j/2) := by
  have pair : Function.Surjective (((data j l 0).comp X).prod ((data j l 1).comp X)) := by
    rintro ⟨m, n⟩
    obtain ⟨z, hm, hn, _⟩ := onto m n 0
    exact ⟨z, Prod.ext hm hn⟩
  let bad (i : Fin t) (x : Word (headBits j)) := ∃ y : Word (headBits j),
    Six.left ((graph j l (slope j a x)).comp X)
      ((graph j l (slope j (b i) y)).comp (Y i)) < radius j
  have few (i : Fin t) : Nat.card {x // bad i x} ≤ 10 * (2 ^ deg j) ^ 6 := by
    simp only [bad, graph, LinearMap.add_comp, LinearMap.comp_assoc]
    exact bad_heads ((data j l 0).comp X) ((data j l 1).comp X)
      ((data j l 0).comp (Y i)) ((data j l 1).comp (Y i)) a (b i) hp (hne i).symm pair
  refine (average_heads (ε := (2:ℝ)^(headBits j*t) / 2^precision j)
    bad f few (by positivity) unit ?_).trans (bias_budget hj ht)
  exact fun x hx => good x fun i y => le_of_not_gt fun h => hx i ⟨y, h⟩

/-- A uniform affine reading with distinct advice has small character bias
against a rival reading and any affine sign. -/
theorem eval_bias {j l w d t p : ℕ} (V : Word w → Word l) (B : Fin t → Word w → Word l)
    (a : Word p) (b : Fin t → Word p) (hV : AffineWord V) (hB : ∀ i, AffineWord (B i))
    (full : ∀ x, marginalLaw (fair w) V x = fair l x) (hne : ∀ i, b i ≠ a)
    (hl : needed j ≤ l) (hd : d ≤ deg j) (hp : p ≤ deg j) (hj : 16 ≤ deg j)
    (ht : t ≤ 1) (u : Word d) (hu : u ≠ 0) (v : Fin t → Word d)
    (L : Word w →ₗ[𝔽] 𝔽) (c : 𝔽) :
    |avg (fun z => phase u (Cubic.eval j d (V z) a) *
      (∏ i, phase (v i) (Cubic.eval j d (B i z) (b i))) * sign (L z + c = 0))| ≤
      1 / (2:ℝ)^(deg j/2) := by
  obtain ⟨A, α, eV⟩ := hV
  have sur : Function.Surjective A := by
    intro x
    obtain ⟨z, hz⟩ := AdviceLift.onto full (x + α)
    rw [eV] at hz
    exact ⟨z, add_right_cancel hz⟩
  obtain ⟨R, T, splitAvg, readHead, onto⟩ := split_H A sur α hl
  unfold AffineWord at hB
  choose C β eB using hB
  let X := A.comp R
  let Y (i : Fin t) := (C i).comp R
  rw [splitAvg]
  refine separated_heads (j := j) X Y a b hne hp hj ht onto _ ?_ ?_
  · intro x
    refine (Avg.abs_le _).trans (Avg.le fun z => ?_)
    simp only [abs_mul, abs_prod, Fourier.abs_phase, prod_const_one, one_mul]
    unfold sign
    split <;> simp
  intro x hx
  have hd' : d ≤ deg (big j) := by
    refine hd.trans (le_trans ?_ (radius_le_deg j))
    unfold radius precision
    omega
  have honest (z : Word w) : Cubic.eval j d (V (R z + T x)) a =
      fixed j d (slope j a x) (X z + (A (T x) + α)) := by
    rw [eV, Cubic.eval, readHead, map_add, add_assoc]
    rfl
  have rival (i : Fin t) (z : Word w) :
      B i (R z + T x) = Y i z + (C i (T x) + β i) := by
    rw [eB, map_add, add_assoc]
    rfl
  have offset (z : Word w) :
      L (R z + T x) + c = (L.comp R) z + (L (T x) + c) := by
    rw [map_add, add_assoc]
    rfl
  simp only [honest, rival, offset]
  exact restore_bias (j := j) X Y (A (T x) + α) (fun i => C i (T x) + β i)
    (slope j a x) b u v (L.comp R) (L (T x) + c) hd' ht hu onto hx

end PolylogExtractors.Cubic

end

/-! ## The cubic key with a bounded centered test and any affine character -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- Assume the first affine map is onto. For distinct names the comparison holds
    against every binary character, with no rank restriction on the second affine map. -/
@[expose] def Starts (K : Word v → Word (p+p) → Word d) :=
  ∀ {m : ℕ} (V W : Word m → Word v), AffineWord V → AffineWord W →
    Function.Surjective V → ∀ a b, b ≠ a →
    ∀ f : Word d → Word d → ℝ, (∀ y, Weight (fun x => f x y)) → (∀ y, ∑ x, f x y = 0) →
    SmallBias (fun z => f (K (V z) a) (K (W z) b)) (1/(2:ℝ)^d)

theorem cubic_starts {j : ℕ} (hl : Cubic.needed j ≤ v) (hp : p+p ≤ Tower.deg j)
    (hd : 16*(d+1) ≤ Tower.deg j) :
    Starts (v := v) (p := p) (Cubic.eval j d) := by
  intro m V W hV hW hs a b hne f hf hz c
  have hh (u : Word d) (hu : u ≠ 0) (t : Word d) :
      SmallBias (fun z => phase u (Cubic.eval j d (V z) a) *
        phase t (Cubic.eval j d (W z) b)) (1/(2:ℝ)^(Tower.deg j/2)) := by
    intro e
    have z := Cubic.eval_bias (t := 1) V (fun _ => W) a (fun _ => b) hV (fun _ => hW)
      (AdviceLift.uniform (Shift.Plain.of_word hV) hs) (fun _ => hne)
      hl (by omega) hp (by omega) (by decide) u hu (fun _ => t) (Flat.linear e) 0
    simpa only [Fin.prod_univ_one,add_zero,show ∀ x, phase e x =
      sign (Flat.linear e x = 0) from fun x => Fourier.swap e x,mul_comm _ (sign _)] using z
  refine (from_characters (by positivity) _ _ hh f hf hz c).trans ?_
  rw [← mul_assoc, ← pow_add]
  exact History.Schedule.scaled_fee (by omega)

end PolylogExtractors.Comparison

end

/-! ## Combining low-cost sets over complementary directions -/

section

open Classical Finset
namespace PolylogExtractors.Thick.Thin

local notation "𝔽" => ZMod 2

/-- The deficit in the logarithm of the cardinality accumulates additively. -/
private theorem volume {u b s t q : ℕ}
    (hs : (2:ℝ)^u ≤ (s:ℝ) * 2^((u:ℝ)/q))
    (ht : (2:ℝ)^b ≤ (t:ℝ) * 2^((b:ℝ)/q)) :
    (2:ℝ)^(u+b) ≤ ((s*t:ℕ):ℝ) * 2^((↑(u+b:ℕ):ℝ)/q) := by
  rw [pow_add, Nat.cast_mul, Nat.cast_add, add_div, Real.rpow_add (by norm_num : (0:ℝ) < 2),
    mul_mul_mul_comm]
  exact mul_le_mul hs ht (by positivity) (by positivity)

/-- Since the new witnesses are separated in the current quotient, addition
is injective on their product with the old witnesses in the kernel. -/
theorem combine {N m b n l q : ℕ} {g : Word N → ℕ}
    {D : Word N →ₗ[𝔽] Word m} {E : Word b →ₗ[𝔽] Word m}
    {Q : Word m →ₗ[𝔽] Word (m-b)} {A : Finset (Word N)} {Y : Finset (Word b)}
    {d : Word b} {f : Word b → Word N}
    (hg : Triangle g) (hm : m ≤ N) (hb : b ≤ m)
    (hE : Function.Injective E) (hQ : ∀ x, Q x = 0 ↔ ∃ y, E y = x)
    (hA : (2:ℝ)^(N-m) ≤ (A.card:ℝ) * 2^((↑(N-m:ℕ):ℝ)/q))
    (hAx : ∀ x ∈ A, D x = 0 ∧ g x ≤ n)
    (hY : (2:ℝ)^b ≤ (Y.card:ℝ) * 2^((b:ℝ)/q))
    (hf : ∀ y ∈ Y, g (f y) ≤ l ∧ D (f y) = E (y+d)) :
    ∃ A' : Finset (Word N),
      (2:ℝ)^(N-(m-b)) ≤ (A'.card:ℝ)*2^((↑(N-(m-b):ℕ):ℝ)/q) ∧
      ∀ x ∈ A', Q (D x) = 0 ∧ g x ≤ n+l := by
  let F : Word N × Word b → Word N := fun v => v.1 + f v.2
  have hin : Set.InjOn F ↑(A ×ˢ Y) := by
    rintro ⟨x,y⟩ hv ⟨x',y'⟩ hw he
    obtain ⟨hx,hy⟩ := mem_product.mp hv
    obtain ⟨hx',hy'⟩ := mem_product.mp hw
    change x + f y = x' + f y' at he
    have h := congrArg D he
    rw [map_add, map_add, (hAx x hx).1, (hAx x' hx').1,
      zero_add, zero_add, (hf y hy).2, (hf y' hy').2] at h
    have : y = y' := add_right_cancel (hE h)
    subst y'
    exact Prod.ext (add_right_cancel he) rfl
  refine ⟨(A ×ˢ Y).image F, ?_, ?_⟩
  · rw [card_image_iff.mpr hin, card_product, show N-(m-b) = N-m+b by omega]
    exact volume hA hY
  intro w hw
  obtain ⟨⟨x,y⟩,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨hx,hy⟩ := mem_product.mp hv
  change Q (D (x + f y)) = 0 ∧ g (x + f y) ≤ n+l
  rw [map_add D, (hAx x hx).1, zero_add, (hf y hy).2]
  exact ⟨(hQ _).mpr ⟨_,rfl⟩,(hg.2 x _).trans (Nat.add_le_add (hAx _ hx).2 (hf _ hy).1)⟩

end PolylogExtractors.Thick.Thin

end

/-! ## Integer budgets for the density step -/

section

namespace PolylogExtractors.Thick.Thin

/-- Round the density parameter up. The quotient is at least one, so rounding
at most doubles it. -/
theorem exists_density_budget {C N b t : ℕ} (hC : 1 ≤ C) (ht : 1 ≤ t)
    (htb : t ≤ b) :
    ∃ p : ℕ, (C : ℝ) * scale N / ((t : ℝ) / (2 * b)) ≤ p ∧
      (2 * p) * t ≤ 8 * C * scale N * b := by
  have hs : 0 < scale N := by unfold scale; omega
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
  let x : ℝ := 2 * (C : ℝ) * scale N * b / t
  have hx : 1 ≤ x := by
    apply (le_div_iff₀ ht').2
    rw [one_mul]
    have hpos : 0 < 2 * C * scale N := by positivity
    exact_mod_cast htb.trans (Nat.le_mul_of_pos_left b hpos)
  refine ⟨⌈x⌉₊, ?_, ?_⟩
  · rw [div_div_eq_mul_div]
    calc
      _ = x := by unfold x; ring
      _ ≤ _ := Nat.le_ceil x
  · have hp : (2 : ℝ) * ⌈x⌉₊ * t ≤ 8 * C * scale N * b := by
      apply (le_div_iff₀ ht').mp
      calc
        _ ≤ 2 * (x + x) := by
          have hceil := Nat.ceil_lt_add_one (zero_le_one.trans hx)
          exact mul_le_mul_of_nonneg_left (hceil.le.trans (add_le_add le_rfl hx)) (by norm_num)
        _ = _ := by unfold x; ring
    exact_mod_cast hp

/-- The integer threshold fits the available rank and recovers it up to a factor of two. -/
theorem threshold_bounds {N R : ℕ} (hR : 32 * scale N ≤ R) :
    let t := R / (16 * scale N)
    1 ≤ t ∧ 16 * t * scale N ≤ R ∧ R ≤ 32 * t * scale N := by
  let t := R / (16 * scale N)
  have hd : 0 < 16 * scale N := by unfold scale; omega
  have ht : 1 ≤ t := Nat.div_pos (by omega) hd
  refine ⟨ht, ?_, ?_⟩
  · calc
      16 * t * scale N = 16 * scale N * t := mul_right_comm _ _ _
      _ ≤ R := Nat.mul_div_le _ _
  · calc
      R ≤ 16 * scale N * (t + 1) := (Nat.lt_mul_div_succ R hd).le
      _ ≤ 16 * scale N * (2 * t) := Nat.mul_le_mul_left _ (by omega)
      _ = 32 * t * scale N := by ring

/-- Convert the accumulated threshold bound to a rank bound. -/
theorem cost_mul_rank_le {C J N R t n r : ℕ} (hR : R ≤ 32 * t * scale J)
    (hn : n * t ≤ 8 * C * scale J * N * r) :
    n * R ≤ 256 * C * scale J ^ 2 * N * r := by
  calc
    n * R ≤ n * (32 * t * scale J) := Nat.mul_le_mul_left n hR
    _ = n * t * (32 * scale J) := by ring
    _ ≤ 8 * C * scale J * N * r * (32 * scale J) := Nat.mul_le_mul_right _ hn
    _ = 256 * C * scale J ^ 2 * N * r := by ring

/-- A drop of dimension by `b` pays for the added kernel cost. -/
theorem kernel_budget {C J N m b t n p r : ℕ} (hbm : b ≤ m) (hmN : m ≤ N)
    (hn : n * t ≤ 8 * C * scale J * (N - m) * r)
    (hp : (2 * p) * t ≤ 8 * C * scale J * b) :
    (n + 2 * p * r) * t ≤ 8 * C * scale J * (N - (m - b)) * r := by
  have hsub : N - (m - b) = N - m + b := by omega
  rw [hsub, mul_add, add_mul, add_mul, mul_right_comm (2 * p) r t]
  exact Nat.add_le_add hn (Nat.mul_le_mul_right r hp)

end PolylogExtractors.Thick.Thin

end

/-! ## Realizing an entire translated sum support -/

section

open Classical Finset
namespace PolylogExtractors.Thick.Thin

local notation "𝔽" => ZMod 2

/-- A fixed supported tuple cancels the translate. The resulting `D`-images are
    distinct when `E` is injective. -/
theorem lifts {N m b r p q : ℕ} {g : Word N → ℕ}
    {D : Word N →ₗ[𝔽] Word m} {E : Word b →ₗ[𝔽] Word m}
    {s : Finset (Word N)} {z : Word m} {a : Word m → Word b} {μ : Word m → ℝ}
    (hg : Triangle g) (hs : ∀ x ∈ s, g x ≤ r)
    (hμ : Source μ 0)
    (hsupp : ∀ w, 0 < μ w → w ∈ s.image D ∧ w = z + E (a w))
    (hsum : WalshRank.SumBound p μ a ((2:ℝ)^((b:ℝ)/q))) :
    ∃ (A : Finset (Word b)) (d : Word b) (f : Word b → Word N),
      (2:ℝ)^b ≤ (A.card:ℝ)*2^((b:ℝ)/q) ∧
      ∀ y ∈ A, g (f y) ≤ 2*p*r ∧ D (f y) = E (y + d) := by
  obtain ⟨A,hA,hw⟩ := support hμ hsum
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x, μ x ≠ 0 by rw [hμ.2.1]; norm_num)
  let v : Fin p → Word m := fun _ => x
  have hv (i) : 0 < μ (v i) := (hμ.1 x).lt_of_ne hx.symm
  let d := ∑ i, a (v i)
  suffices h : ∀ y ∈ A, ∃ c, g c ≤ 2*p*r ∧ D c = E (y + d) by
    choose! f hf using h
    exact ⟨A,d,f,hA,hf⟩
  intro y hy
  obtain ⟨u,hu,hsu⟩ := hw y hy
  -- The common translate cancels within each pair.
  have pair (i : Fin p) :
      ∃ w : Word N, g w ≤ 2 * r ∧ D w = E (a (u i) + a (v i)) := by
    obtain ⟨huD, huz⟩ := hsupp _ (hu i)
    obtain ⟨hvD, hvz⟩ := hsupp _ (hv i)
    obtain ⟨l, hl, hDl⟩ := mem_image.mp huD
    obtain ⟨k, hk, hDk⟩ := mem_image.mp hvD
    refine ⟨l + k, ?_, ?_⟩
    · rw [two_mul]
      exact (hg.2 l k).trans (Nat.add_le_add (hs l hl) (hs k hk))
    · rw [map_add, hDl.trans huz, hDk.trans hvz, add_add_add_comm, ZModModule.add_self,
        zero_add, map_add]
  choose w hw hDw using pair
  let c := ∑ i, w i
  have hc : g c ≤ 2 * p * r := by
    calc
      g c ≤ ∑ i, g (w i) := le_sum_of_subadditive g hg.1.le hg.2 univ w
      _ ≤ ∑ _i : Fin p, 2 * r := sum_le_sum fun i _ => hw i
      _ = 2 * p * r := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc, mul_comm p 2]
  refine ⟨c,hc,?_⟩
  unfold d c
  rw [map_sum, ← hsu, ← sum_add_distrib, map_sum]
  exact sum_congr rfl fun i _ => hDw i

end PolylogExtractors.Thick.Thin

end
