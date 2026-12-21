module

public import PECodecLabels

public section
noncomputable section

/-! # Averaging a Euclidean norm -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Limit

variable {X I : Type} [Fintype X] [Fintype I]

theorem euclidean (f : I → X → ℝ) :
    Real.sqrt (∑ x, (avg fun i => |f i x|)^2) ≤
      avg (fun i => Real.sqrt (∑ x, (f i x)^2)) := by
  let u := fun x => avg (fun i => |f i x|)
  let V := ∑ x, (u x)^2
  have hv : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have key (i : I) : ∑ x, u x * |f i x| ≤
      Real.sqrt V * Real.sqrt (∑ x, (f i x)^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    have w := sum_mul_sq_le_sq_mul_sq univ u (fun x => |f i x|)
    have t : 0 ≤ ∑ x, (f i x)^2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow,Real.sq_sqrt hv,Real.sq_sqrt t]
    simpa only [sq_abs] using w
  have h := Avg.mono key
  rw [Avg.sum,Avg.cmul] at h
  simp only [Avg.cmul] at h
  have eq : ∑ x, u x * avg (fun i => |f i x|) = Real.sqrt V * Real.sqrt V := by
    rw [Real.mul_self_sqrt hv]
    simp only [V,u,sq]
  rw [eq] at h
  rcases hv.eq_or_lt with e|e
  · change Real.sqrt V ≤ _
    rw [← e,Real.sqrt_zero]
    exact Avg.nonneg fun _ => Real.sqrt_nonneg _
  exact le_of_mul_le_mul_left h (Real.sqrt_pos.mpr e)

end Limit

end PolylogExtractors.SplitState

end

/-! ## Two independent sign vectors test a rectangle -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Limit
variable {n : ℕ}

abbrev Signs (n : ℕ) := Word n → Bool

@[expose] def parity (σ : Signs n) (x : Word n) : ℝ := if σ x then 1 else -1

@[expose] def bilinear (c : WordPair n → ℝ) (σ τ : Signs n) :=
  ∑ s, c s * parity τ s.2 * parity σ s.1

theorem rad_word (u : Word n → ℝ) :
    Real.sqrt ((∑ x, u x ^ 2) / 3) ≤ avg (fun τ : Signs n => |∑ x, u x * parity τ x|) := by
  have h := rad_mean_lower u
  rw [Subsingleton.elim (fun x y : Word n => propDecidable (x = y))
    (inferInstance : DecidableEq (Word n))] at h
  exact h

theorem two_signs (c : WordPair n → ℝ) :
    Real.sqrt ((∑ s, c s ^ 2) / 9) ≤
      avg (fun τ : Signs n => avg fun σ : Signs n => |bilinear c σ τ|) := by
  let f := fun (τ : Signs n) (x : Word n) => ∑ y, c (x,y) * parity τ y
  have v (x) : (∑ y, c (x,y) ^ 2) / 3 ≤ (avg fun τ => |f τ x|)^2 := by
    have q : 0 ≤ (∑ y, c (x,y)^2) / 3 :=
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    exact (Real.sq_sqrt q).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (rad_word (fun y => c (x,y))) 2)
  have w := Real.sqrt_le_sqrt (sum_le_sum (s := univ) fun x _ => v x)
  rw [← sum_div,← Fintype.sum_prod_type (fun s => c s ^ 2)] at w
  have h := div_le_div_of_nonneg_right (w.trans (euclidean f)) (Real.sqrt_nonneg 3)
  rw [← Real.sqrt_div (by exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)),
    show ∀ x : ℝ, x / 3 / 3 = x / 9 from fun x => by ring,← Avg.div] at h
  refine h.trans (Avg.mono ?_)
  intro τ
  rw [← Real.sqrt_div (show 0 ≤ ∑ x, (f τ x)^2 from sum_nonneg fun _ _ => sq_nonneg _)]
  refine (rad_word (f τ)).trans ?_
  simp only [bilinear,avg,Fintype.sum_prod_type,f,parity,sum_mul,le_refl]

end Limit

end PolylogExtractors.SplitState

end

/-! ## A support-sensitive estimate for two sign vectors -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Limit

theorem square_lower {n : ℕ} (a w : WordPair n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ y, 0 ≤ w y) (hwa : ∀ y, w y ≤ |a y|) :
    c / 2 * (1 - ((univ.filter fun y => 0 < w y).card : ℝ) * c ^ 2 / 3) *
      (∑ y, w y) ≤ avg (fun τ : Signs n => avg fun σ : Signs n => |bilinear a σ τ|) := by
  refine le_trans ?_ (two_signs a)
  convert support_estimate (r := 9) (by norm_num) a w
    (c := c/3) (by positivity) hw hwa using 1
  ring

end Limit

end PolylogExtractors.SplitState

end

/-! ## Comparison of two messages on the same labels -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem complement {X : Type} [Fintype X] {u : X → ℝ} (a : Source u 0)
    (P : X → Prop) : chance u (fun x => ¬ P x) = 1 - chance u P :=
  eq_sub_iff_add_eq.mpr (Mosaic.Joint.prob_compl a P)

theorem Labels.event (h : Labels μ a b ε) (hμ : ∀ z, Source (μ z) 0)
    (z z' : Word k) (f : Word n → Word a) (g : Word n → Word b)
    (P : Word a × Word b → Prop) :
    chance (μ z) (fun s => P (f s.1,g s.2)) ≤
      chance (μ z') (fun s => P (f s.1,g s.2)) + 2*ε := by
  obtain ⟨R,w⟩ := h f g
  have c := w z' (fun s => ¬P s)
  change chance (μ z') (fun s => ¬P (f s.1,g s.2)) ≤
    chance (independent n) (fun s => ¬(P ∘ R) s) + ε at c
  rw [complement (hμ z') (fun s => P (f s.1,g s.2)),
    complement (independent_source n) (P ∘ R)] at c
  linarith only [c,w z P]

theorem Labels.score (h : Labels μ a b ε) (hμ : ∀ z, Source (μ z) 0)
    (z z' : Word k) (f : Word n → Word a) (g : Word n → Word b)
    (P : Word a × Word b → Prop) :
    ∑ s, (μ z s - μ z' s) * sign (P (f s.1,g s.2)) ≤ 4*ε := by
  have e := h.event hμ z z' f g P
  have key (s : WordPair n) : (μ z s - μ z' s) * sign (P (f s.1,g s.2)) =
      2*(μ z s*(if P (f s.1,g s.2) then 1 else 0)) -
      2*(μ z' s*(if P (f s.1,g s.2) then 1 else 0)) - (μ z s - μ z' s) := by
    by_cases b : P (f s.1,g s.2) <;> simp [sign,b]
    ring
  simp only [key,sum_sub_distrib,← mul_sum,(hμ z).2.1,(hμ z').2.1]
  unfold chance Mosaic.Joint.prob at e
  linarith only [e]

end Limit

end PolylogExtractors.SplitState

end

/-! ## Testing signed rows and the mass shared with one reference message -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

/-- Sign of the discrepancy in a label class, with ties counted as positive. -/
@[expose] def face (r : ℝ) : ℝ := orientation r

theorem face_abs (r : ℝ) : r * face r = |r| := orientation_abs r

theorem Labels.signed (h : Labels μ n (a+1) ε) (hμ : ∀ z, Source (μ z) 0)
    (z z' : Word k)
    (g : Word n → Word a) (σ : Word n → Bool) :
    ∑ x, ∑ j, |gap μ z z' g σ x j| ≤ 4*ε := by
  let send := fun y => prepend (if σ y then 1 else 0) (g y)
  let P := fun (x : Word n) (s : Word (a+1)) =>
    (s 0 = 1 ↔ 0 ≤ gap μ z z' g σ x (fun i => s i.succ))
  have key (x y : Word n) : sign (P x (send y)) =
      (if σ y = true then 1 else -1 : ℝ) * face (gap μ z z' g σ x (g y)) := by
    have hf : (fun i : Fin a => (send y) i.succ) = g y := by funext i; rfl
    have hb : send y 0 = if σ y then 1 else 0 := rfl
    unfold P
    rw [hf,hb]
    by_cases hs : σ y = true <;> by_cases ht : 0 ≤ gap μ z z' g σ x (g y) <;>
      simp [hs,ht,face,orientation,sign]
  have score := h.score hμ z z' id send (fun s => P s.1 s.2)
  simp only [id_eq] at score
  rw [Fintype.sum_prod_type] at score
  apply le_trans _ score
  apply le_of_eq
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ j, gap μ z z' g σ x j * face (gap μ z z' g σ x j) :=
      sum_congr rfl fun j _ => (face_abs _).symm
    _ = _ := by
      unfold gap
      simp only [sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [key]
      simp only [sum_ite_eq, mem_univ, ↓reduceIte, gap, mul_assoc]

theorem Labels.overlap_mass (h : Labels μ n ℓ ε) (hμ : ∀ z, Source (μ z) 0)
    (z : Word k) : 1 - 2*ε ≤ ∑ x, overlap μ z x := by
  let u := fun x => @ite ℝ (row μ 0 x ≤ row μ z x) (propDecidable _) 1 0
  have event := h.event hμ z 0 id (fun _ => 0) (fun s => row μ 0 s.1 ≤ row μ z s.1)
  unfold chance Mosaic.Joint.prob at event
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at event
  change (∑ x, ∑ y, μ z (x,y) * u x) ≤ (∑ x, ∑ y, μ 0 (x,y) * u x) + 2*ε at event
  simp only [← sum_mul] at event
  change ∑ x, row μ z x * u x ≤ (∑ x, row μ 0 x * u x) + 2*ε at event
  have eq (x : Word n) : overlap μ z x = row μ z x - row μ z x * u x + row μ 0 x * u x := by
    by_cases hx : row μ 0 x ≤ row μ z x
    · simp [overlap, u, hx]
    · simp [overlap, min_eq_left (le_of_not_ge hx), u, hx]
  simp only [eq, sum_add_distrib, sum_sub_distrib, row_total hμ]
  linarith only [event]

end Limit

end PolylogExtractors.SplitState

end

/-! ## Signs and simultaneous labels for the two states -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

@[expose] def pair (f : Word n → Word a) (g : Word n → Word b) (s : WordPair n) :=
  (f s.1,g s.2)

@[expose] def send (f : Word n → Word a) (σ : Signs n) (x : Word n) : Word (a+1) :=
  prepend (if σ x then 1 else 0) (f x)

@[expose] def testPair (V : Word a × Word b → ℝ) (q : Word (a+1) × Word (b+1)) :=
  ((q.2 0 = 1 ↔ q.1 0 = 1) ↔ 0 ≤ V ((fun i => q.1 i.succ),(fun j => q.2 j.succ)))

theorem pair_sign (f : Word n → Word a) (g : Word n → Word b) (σ τ : Signs n)
    (V : Word a × Word b → ℝ) (s : WordPair n) :
    sign (testPair V (send f σ s.1,send g τ s.2)) =
      parity τ s.2 * parity σ s.1 * face (V (pair f g s)) := by
  have e : (fun i : Fin a => (send f σ s.1) i.succ) = f s.1 := by funext i; rfl
  have d : (fun i : Fin b => (send g τ s.2) i.succ) = g s.2 := by funext i; rfl
  have x : send f σ s.1 0 = if σ s.1 then 1 else 0 := rfl
  have y : send g τ s.2 0 = if τ s.2 then 1 else 0 := rfl
  simp only [testPair,e,d,x,y,pair,parity]
  by_cases hs : σ s.1 = true <;> by_cases ht : τ s.2 = true <;>
    by_cases hv : 0 ≤ V (f s.1,g s.2) <;> simp [hs,ht,hv,face,orientation,sign]

@[expose] def bin (e : WordPair n → Word a × Word b) (w : WordPair n → ℝ)
    (j : Word a × Word b) (s : WordPair n) := if e s = j then w s else 0

theorem transfer (e : WordPair n → Word a × Word b) (w : WordPair n → ℝ)
    (σ τ : Signs n) (V : Word a × Word b → ℝ) :
    ∑ j, bilinear (bin e w j) σ τ * V j =
      ∑ s, w s * (parity τ s.2 * parity σ s.1 * V (e s)) := by
  simp only [bilinear,bin,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [mul_assoc]

end Limit

end PolylogExtractors.SplitState

end

/-! ## Signed discrepancy across all pairs of labels -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

@[expose] def support (w : WordPair n → ℝ) := univ.filter fun s => 0 < w s

@[expose] def count (e : WordPair n → Word a × Word b) (T : Finset (WordPair n))
    (j : Word a × Word b) : ℝ := ∑ s ∈ T, if e s = j then 1 else 0

theorem restricted (e : WordPair n → Word a × Word b) (w u : WordPair n → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hw : ∀ s, 0 ≤ w s) (hu : ∀ s, w s ≤ |u s|) (j : Word a × Word b) :
    marginalLaw w e j * (c / 2 * (1 - count e (support w) j * c^2 / 3)) ≤
      avg (fun τ : Signs n => avg fun σ : Signs n => |bilinear (bin e u j) σ τ|) := by
  have l : ∀ s, 0 ≤ bin e w j s := by
    intro s
    by_cases h : e s = j <;> simp [bin,h,hw]
  have v : ∀ s, bin e w j s ≤ |bin e u j s| := by
    intro s
    by_cases h : e s = j <;> simp [bin,h,hu]
  have h := square_lower _ _ hc l v
  have b' : (univ.filter fun s => 0 < bin e w j s) = (support w).filter fun s => e s = j := by
    ext s
    rw [mem_filter,mem_filter,support,mem_filter]
    by_cases d : e s = j <;> simp [bin,d]
  have l' : marginalLaw w e j = ∑ s, bin e w j s := by
    refine sum_congr rfl fun s _ => ?_
    by_cases d : e s = j <;> simp [bin,d]
  rw [mul_comm,l',count,← sum_filter,sum_const,nsmul_eq_mul,mul_one,← b']
  exact h

end Limit

end PolylogExtractors.SplitState

end
