module

public import PEArcProofPairing
public import PEPairsBias

public section
noncomputable section

/-! # Bias of one graph with fixed slopes -/

section

open Classical

namespace PolylogExtractors.Cubic

open Tower
local notation "𝔽" => ZMod 2

variable {j l w d t : ℕ}

theorem radius_le_deg (j : ℕ) : radius j ≤ deg (big j) := by
  have := room j
  omega

private theorem project_ne {k : ℕ} (hd : d ≤ deg k) {u : Word d} (hu : u ≠ 0) :
    (Flat.linear u).comp ((Six.cut (deg k) d 0).comp (bits k).toLinearMap) ≠ 0 := by
  intro h
  have e : Flat.linear u = 0 := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := ((Window.onto hd).comp (bits k).surjective) y
    exact LinearMap.congr_fun h x
  exact hu (by rw [← Flat.coords_linear u, e]; funext; rfl)

private theorem fixed_phase (u : Word d) (a : K (big j)) (s x : Word l) :
    phase u (fixed j d a (s + x)) =
      Bit.phase (((Flat.linear u).comp (project j d))
        ((data j l 2 s + data j l 2 x) * (graph j l a s + graph j l a x) ^ (3 : ℕ))) := by
  rw [Fourier.swap, fixed, map_add, map_add]
  rfl

private theorem phase_prod (f : Fin t → 𝔽) (S : Finset (Fin t)) :
    (∏ i ∈ S, Bit.phase (f i)) = Bit.phase (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp [Bit.phase, sign]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Bit.product]

/-- With all slopes fixed, a nontrivial character of the distinguished output
has small bias against a rival character and any affine sign. -/
theorem fixed_bias (X : Word w →ₗ[𝔽] Word l) (Y : Fin t → Word w →ₗ[𝔽] Word l)
    (x : Word l) (y : Fin t → Word l) (a : K (big j)) (b : Fin t → K (big j))
    (u : Word d) (v : Fin t → Word d) (L : Word w →ₗ[𝔽] 𝔽) (c : 𝔽)
    (hd : d ≤ deg (big j)) (ht : t ≤ 1) (hu : u ≠ 0)
    (onto : ∀ m n p : K (big j), ∃ z, data j l 0 (X z) = m ∧
      data j l 1 (X z) = n ∧ data j l 2 (X z) = p)
    (high : ∀ i, radius j ≤ Six.left ((graph j l a).comp X)
      ((graph j l (b i)).comp (Y i))) :
    |avg (fun z => phase u (fixed j d a (X z + x)) *
      (∏ i, phase (v i) (fixed j d (b i) (Y i z + y i))) * sign (L z + c = 0))| ≤
      1 / (2:ℝ)^precision j := by
  have pair (m p : K (big j)) : ∃ z, ((graph j l a).comp X) z = m ∧
      ((data j l 2).comp X) z = p := by
    obtain ⟨z, hm, hn, hp⟩ := onto m 0 p
    refine ⟨z, ?_, hp⟩
    change data j l 0 (X z) + Six.times a (data j l 1 (X z)) = m
    rw [hm, hn, map_zero, add_zero]
  have hL : radius j ≤ Six.rk ((graph j l a).comp X) := by
    have sur : Function.Surjective ((graph j l a).comp X) := by
      intro m
      obtain ⟨z, h, _⟩ := pair m 0
      exact ⟨z, h⟩
    rw [Six.rk, LinearMap.range_eq_top.mpr sur, finrank_top, Six.width]
    exact radius_le_deg j
  have hB : Function.Surjective (((data j l 2).comp X).domRestrict
      (LinearMap.ker ((graph j l a).comp X))) := by
    intro p
    obtain ⟨z, h, hp⟩ := pair 0 p
    exact ⟨⟨z, LinearMap.mem_ker.mpr h⟩, hp⟩
  have hc : 2 * Fintype.card (Fin t) ≤ 2 := by rw [Fintype.card_fin]; omega
  have hr : 2^(2+1) * precision j + 2 ≤ radius j := by unfold radius; omega
  have main := Moore.bias (D := 2) (G := precision j) (r := radius j)
    ((graph j l a).comp X) ((data j l 2).comp X) (graph j l a x) (data j l 2 x)
    ((Flat.linear u).comp (project j d))
    (fun i : Fin t => (graph j l (b i)).comp (Y i))
    (fun i => (data j l 2).comp (Y i))
    (fun i => graph j l (b i) (y i)) (fun i => data j l 2 (y i))
    (fun i => (Flat.linear (v i)).comp (project j d)) (fun _ => 2) L c
    (project_ne hd hu) hB hL (fun i _ => high i) hc (by decide) hr
  refine le_trans (le_of_eq ?_) main
  congr 1
  apply Avg.cong
  intro z
  simp only [fixed_phase, phase_prod]
  rw [Bit.product]
  exact Bit.product _ (L z + c)

end PolylogExtractors.Cubic

end

/-! ## Restoring the rival slopes from their affine heads -/

section

open Classical

namespace PolylogExtractors.Cubic

open Finset Tower
open Arc (head headBits)
local notation "𝔽" => ZMod 2

variable {w n t : ℕ} {ε : ℝ}

/-- Each Fourier term of an affine equality only changes the test parity. -/
private theorem affine_cell (A : Word w → Word n) (hA : AffineWord A) (h : Word n)
    (F : Word w → ℝ) (L : Word w →ₗ[𝔽] 𝔽) (c : 𝔽)
    (bound : ∀ (M : Word w →ₗ[𝔽] 𝔽) (b : 𝔽), |avg fun z => F z * sign (M z + b = 0)| ≤ ε) :
    |avg fun z => F z * sign (L z + c = 0) * (if A z = h then 1 else 0)| ≤ ε := by
  obtain ⟨T, a, ha⟩ := hA
  simp_rw [AdviceLift.atom, ← Avg.cmul]
  rw [Avg.interchange]
  refine (Avg.abs_le _).trans (Avg.le fun r => ?_)
  have parity (z : Word w) : sign (L z + c = 0) * phase r (A z) =
      sign ((L + (Flat.linear r).comp T) z + (c + Flat.linear r a) = 0) := by
    rw [ha, Fourier.swap]
    change Bit.phase (L z + c) * Bit.phase (Flat.linear r (T z + a)) = _
    rw [Bit.product, map_add, add_add_add_comm]
    rfl
  simp only [← mul_assoc, Avg.mulc, abs_mul, Fourier.abs_phase, mul_one]
  simp only [mul_assoc (F _), parity]
  exact bound _ _

/-- Sum over the entire tuple of head values, including any impossible tuples. -/
private theorem heads_bias (A : Word w → Fin t → Word n)
    (hA : AffineWord fun z => Strip.pack (A z))
    (F : (Fin t → Word n) → Word w → ℝ) (L : Word w →ₗ[𝔽] 𝔽) (c : 𝔽)
    (bound : ∀ h (M : Word w →ₗ[𝔽] 𝔽) (b : 𝔽),
      |avg fun z => F h z * sign (M z + b = 0)| ≤ ε) :
    |avg fun z => F (A z) z * sign (L z + c = 0)| ≤ (2 : ℝ)^(n*t) * ε := by
  have split (z : Word w) : F (A z) z * sign (L z + c = 0) =
      ∑ h, F h z * sign (L z + c = 0) *
        (if Strip.pack (A z) = Strip.pack h then 1 else 0) := by
    simp only [Strip.inj.eq_iff, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  simp_rw [split, Avg.sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have total := sum_le_sum (s := univ) fun h _ =>
    affine_cell _ hA (Strip.pack h) (F h) L c (bound h)
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, TV.card_real, ← pow_mul] at total
  exact total

/-- Restore each rival's actual slope while keeping the distinguished slope fixed. -/
theorem restore_bias {j l w d t p : ℕ}
    (X : Word w →ₗ[𝔽] Word l) (Y : Fin t → Word w →ₗ[𝔽] Word l)
    (x : Word l) (y : Fin t → Word l) (a : K (big j)) (b : Fin t → Word p)
    (u : Word d) (v : Fin t → Word d) (L : Word w →ₗ[𝔽] 𝔽) (c : 𝔽)
    (hd : d ≤ deg (big j)) (ht : t ≤ 1) (hu : u ≠ 0)
    (onto : ∀ m n p : K (big j), ∃ z, data j l 0 (X z) = m ∧
      data j l 1 (X z) = n ∧ data j l 2 (X z) = p)
    (high : ∀ i h, radius j ≤ Six.left ((graph j l a).comp X)
      ((graph j l (slope j (b i) h)).comp (Y i))) :
    |avg (fun z => phase u (fixed j d a (X z + x)) *
      (∏ i, phase (v i) (Cubic.eval j d (Y i z + y i) (b i))) * sign (L z + c = 0))| ≤
      (2 : ℝ)^(headBits j*t) / (2 : ℝ)^precision j := by
  let A (z : Word w) (i : Fin t) := head j l (Y i z + y i)
  have hA : AffineWord (fun z => Strip.pack (A z)) := by
    let pack : (Fin t → Word (headBits j)) →ₗ[𝔽] Word (t * headBits j) :=
      { toFun := Strip.pack
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨pack.comp (LinearMap.pi fun i => (head j l).comp (Y i)),
      pack (fun i => head j l (y i)), fun z => ?_⟩
    simp only [A, map_add]
    rfl
  let F (h : Fin t → Word (headBits j)) (z : Word w) :=
    phase u (fixed j d a (X z + x)) *
      ∏ i, phase (v i) (fixed j d (slope j (b i) (h i)) (Y i z + y i))
  have total := heads_bias (ε := 1 / (2 : ℝ)^precision j) A hA F L c fun h M e =>
    fixed_bias X Y x y a (fun i => slope j (b i) (h i)) u v M e hd ht hu onto
      (fun i => high i (h i))
  rw [← mul_div_assoc, mul_one] at total
  exact total

end PolylogExtractors.Cubic

end

/-! ## Slicing the honest word at a fixed head -/

section

namespace PolylogExtractors.Cubic

open Tower
open Arc (head headBits)
local notation "𝔽" => ZMod 2

variable {j l w : ℕ}

/-- Prepend one block and shift every window that fits in the tail. -/
private theorem prepend_block {p : ℕ} (h : p ≤ l) (v : Word p) (u : Word (l-p)) :
    ∃ t : Word l, window p 0 t = v ∧
      ∀ d b : ℕ, b + d ≤ l-p → window d (p+b) t = window d b u := by
  obtain ⟨t, ht⟩ := Six.split_onto (Nat.add_sub_of_le h) (v, u)
  have tail : window (l-p) p t = u := congrArg Prod.snd ht
  refine ⟨t, congrArg Prod.fst ht, ?_⟩
  intro d b hb
  rw [← tail]
  funext i
  symm
  rw [window, PolylogExtractors.digit, dite_eq_left (show b + i.val < l-p by omega),
    window, window, Nat.add_assoc]

/-- The four consecutive blocks can be prescribed independently. -/
private theorem blocks_onto {p d : ℕ} (h : p + 3*d ≤ l)
    (v : Word p) (x y c : Word d) :
    ∃ t : Word l, window p 0 t = v ∧ window d (p + 0*d) t = x ∧
      window d (p + 1*d) t = y ∧ window d (p + 2*d) t = c := by
  obtain ⟨u, hu⟩ := Window.onto (show d ≤ l-p-d-d by omega) c
  obtain ⟨r, hr, rc⟩ := prepend_block (show d ≤ l-p-d by omega) y u
  obtain ⟨s, hs, sr⟩ := prepend_block (show d ≤ l-p by omega) x r
  obtain ⟨t, ht, ts⟩ := prepend_block (show p ≤ l by omega) v s
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · rw [zero_mul, ts d 0 (by omega), hs]
  · rw [one_mul, ts d d (by omega)]
    exact (sr d 0 (by omega)).trans hr
  · rw [two_mul, ts d (d+d) (by omega), sr d d (by omega)]
    exact (rc d 0 (by omega)).trans hu

/-- Translate the head for each fixed input, then translate the input
for each fixed head. Both translations preserve the uniform average. -/
private theorem split_avg {p : ℕ} (P : Word w →ₗ[𝔽] Word p)
    (S : Word p →ₗ[𝔽] Word w) (a : Word p) (f : Word w → ℝ) :
    avg f = avg (fun v => avg fun z => f (z - S (P z) + S (v - a))) := by
  have shift (z : Word w) :
      avg (fun v => f (z - S (P z) + S (v - a))) = avg (fun v => f (z + S v)) := by
    rw [← Avg.reindex (Equiv.subRight (a + P z)) (fun v => f (z + S v))]
    apply Avg.cong
    intro v
    change _ = f (z + S (v - (a + P z)))
    rw [← sub_sub, map_sub S (v - a), sub_add_eq_add_sub, add_sub_assoc]
  symm
  rw [Avg.interchange, Avg.cong shift, Avg.interchange]
  exact (Avg.cong (g := fun _ : Word p => avg f) fun v =>
    Avg.reindex (Equiv.addRight (S v)) f).trans (Avg.const _)

/-- Fix the honest head to any value using a common linear direction.
The three data coordinates on that direction still range over all triples. -/
theorem split_H (A : Word w →ₗ[𝔽] Word l) (hA : Function.Surjective A)
    (b : Word l) (h : needed j ≤ l) :
    ∃ (R : Word w →ₗ[𝔽] Word w) (T : Word (headBits j) → Word w),
      (∀ f : Word w → ℝ, avg f = avg (fun v => avg fun z => f (R z + T v))) ∧
      (∀ v z, head j l (A (R z + T v) + b) = v) ∧
      ∀ x y c : K (big j), ∃ z : Word w,
        data j l 0 (A (R z)) = x ∧ data j l 1 (A (R z)) = y ∧ data j l 2 (A (R z)) = c := by
  let P := (head j l).comp A
  have hp : headBits j ≤ l := (Nat.le_add_right _ (3 * deg (big j))).trans h
  have onto : Function.Surjective P := (Window.onto hp).comp hA
  obtain ⟨S, hS⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have sec (v : Word (headBits j)) : P (S v) = v := LinearMap.congr_fun hS v
  let R : Word w →ₗ[𝔽] Word w := LinearMap.id - S.comp P
  refine ⟨R, fun v => S (v - head j l b), split_avg P S (head j l b), ?_, ?_⟩
  · intro v z
    rw [map_add (head j l)]
    change P (z - S (P z) + S (v - head j l b)) + head j l b = v
    rw [map_add, map_sub, sec, sec, sub_self, zero_add, sub_add_cancel]
  · intro x y c
    obtain ⟨u, hv, hx, hy, hc⟩ := blocks_onto h (0 : Word (headBits j))
      (bits (big j) x) (bits (big j) y) (bits (big j) c)
    obtain ⟨z, hz⟩ := hA u
    have hz₀ : P z = 0 := by
      change head j l (A z) = 0
      rw [hz]
      exact hv
    have fixed : R z = z := by
      change z - S (P z) = z
      rw [hz₀, map_zero, sub_zero]
    have read (i : ℕ) (t : K (big j))
        (e : window (deg (big j)) (headBits j + i * deg (big j)) u = bits (big j) t) :
        data j l i u = t := by
      change (bits (big j)).symm (window _ _ u) = t
      rw [e, LinearEquiv.symm_apply_apply]
    refine ⟨z, ?_⟩
    rw [fixed, hz]
    exact ⟨read 0 x hx, read 1 y hy, read 2 c hc⟩

end PolylogExtractors.Cubic

end
