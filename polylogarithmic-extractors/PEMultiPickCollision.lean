module

public import PEMultiPickCompare

public section
noncomputable section

/-! # Restriction to pairwise distinct sums in a correlation estimate -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y : Type} [Fintype X] [Fintype Y] {F : X → Y → ℂ} {b : ℝ}

theorem against.sum_bound {K : Type} [Fintype K] (c : K → ℂ)
    (G : K → X → Y → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (hg : ∀ i, against (G i) b) :
    against (fun x y => ∑ i, c i * G i x y) (Fintype.card K * b) := by
  intro u v hu hv
  have eq : ∑ x, ∑ y, (∑ i, c i * G i x y) * u x * v y =
      ∑ i, c i * ∑ x, ∑ y, G i x y * u x * v y := by
    simp only [sum_mul,mul_sum,mul_assoc]
    rw [sum_comm (s := (univ : Finset K))]
    exact sum_congr rfl fun x _ => sum_comm
  rw [eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : K, b := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (hg i u v hu hv)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

variable {I A : Type} [Fintype I] [LinearOrder I] [Fintype A] [AddCommGroup A]

/-- The distinctness test costs at most one equality comparison per function
from the set of positions to itself. -/
theorem against.distinct (h : against F b) (f : X → I → A) (g : Y → I → A) :
    against (fun x y => F x y * (if Function.Injective (f x + g y) then 1 else 0))
      (Fintype.card (I → I) * b) := by
  let w : I → Unit := fun _ => ()
  let G (t : I → I) (x : X) (y : Y) :=
    F x y * (@ite ℂ (leftDiff f t x = rightDiff g t y) (propDecidable _) 1 0)
  have he (x : X) (y : Y) : F x y * (if Function.Injective (f x + g y) then 1 else 0) =
      ∑ t, patternSign w univ t * G t x y := by
    rw [← test_distinct _ w,partition_expand,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    unfold G
    rw [diff_eq]
    split_ifs <;> ac_rfl
  simp_rw [he]
  exact sum_bound (patternSign w univ) G (patternSign_norm w univ) fun t =>
    h.diagonal (leftDiff f t) (rightDiff g t)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Real parity comparisons, with a distinct-sums restriction -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y I A L : Type} [Fintype X] [Fintype Y] [Fintype I]
  [AddCommGroup A]
  {p : X → ℝ} {q : Y → ℝ} {S : Finset X} {T : Finset Y}
  {f : X → I → A} {g : Y → I → A}

@[expose] def sectionWeight (p : X → ℝ) (q : Y → ℝ) (S : Finset X) (T : Finset Y)
    (f : X → I → A) (g : Y → I → A) (z : X × Y) : ℝ :=
  if z.1 ∈ S ∧ z.2 ∈ T ∧ Function.Injective (f z.1 + g z.2) then p z.1 * q z.2 else 0

theorem probe [LinearOrder I] [Fintype A] [Fintype L] {b : ℝ}
    {F : X → Y → ℂ} (h : against (boxTable p q S T F) b)
    (u : X → L) (v : Y → L) (M : X × Y → Prop) (P : X × Y → ℝ)
    (data : ∀ x y, F x y = if M (x,y) then (P (x,y) : ℂ) else 0) :
    |∑ z, (if M z ∧ u z.1 = v z.2 then sectionWeight p q S T f g z else 0) * P z| ≤
      Fintype.card (I → I) * b := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Fintype.sum_prod_type]
  refine le_trans (le_of_eq (congrArg norm ?_)) (((h.diagonal u v).distinct f g).total)
  simp only [Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [boxTable,data]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;> simp [sectionWeight,hx,hy]
  by_cases he : u x = v y <;> by_cases hm : M (x,y) <;>
    by_cases hd : Function.Injective (f x + g y) <;> simp [he,hm,hd]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Cell characters after freezing the shifts -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Amplify
local notation "𝔽" => ZMod 2

variable {I X Y : Type} [LinearOrder I] [Fintype I] [Fintype X] [Fintype Y]
    {e f l d : ℕ} {p : X → ℝ} {q : Y → ℝ}

/-- A nontrivial character stays nontrivial on a surjective output window. -/
private theorem pull_nonzero {π : Word f →ₗ[𝔽] Word d}
    (onto : Function.Surjective π) {r : Word d} (h : r ≠ 0) :
    (Flat.linear r).comp π ≠ 0 := by
  intro eq
  have z : Flat.linear r = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := onto x
    exact LinearMap.congr_fun eq u
  apply h
  rw [← Flat.coords_linear r, z]
  rfl

/-- Shifts fixed by the bundle transcript can be placed in the bins,
so it suffices to bound characters on the unshifted cell outputs. -/
theorem cell_parity {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
    (hc : TagCorrelation l mul c) (tag : I ↪ Word (e/2)) (room : Fintype.card I + 1 ≤ 2^(e/2))
    (he : e ≤ 2*f*l) {π : Word f →ₗ[𝔽] Word d} (onto : Function.Surjective π)
    (a : X → I → Site e f l) (b : Y → I → Site e f l)
    (hp : Source p 0) (hq : Source q 0) (t : ℕ) :
    pairedParity p q (cellChecks p a) (cellChecks q b)
      (fun i x y => π (taggedProduct mul c (tag i) (a x i + b y i))) t (rowError 1 e) := by
  intro P Q _ _ U hu pos r hr
  obtain ⟨G,path,sub,eq⟩ := half_path hu
  have u := card_le_univ U
  have v := card_pos.mpr pos
  have hg : 1 ≤ G.card := by omega
  have hg' : 2*G.card ≤ 2^(e/2) := by omega
  let β (i : I) := (Flat.linear (r i)).comp π
  have nz (i : I) (hi : i ∈ U) : β i ≠ 0 := pull_nonzero onto (hr i hi)
  have loss : 25*((G.card:ℝ)-G.card) ≤ tagSlack*G.card := by
    rw [sub_self, mul_zero]
    exact mul_nonneg slack_nn (Nat.cast_nonneg G.card)
  have bound := sites hc hg eq hg' sub le_rfl (Subset.refl G) (by omega) he loss
    tag β nz a b hp hq (crossing_cell_caps a hp path) (crossing_cell_caps b hq path)
  refine le_trans ?_ (bound.trans (tag_to_rows (by rw [mul_one]; omega)))
  refine le_of_eq (congrArg abs ?_)
  have swap (i : I) (w : Word f) : phase (r i) (π w) = sign (β i w = 0) :=
    Fourier.swap _ _
  simp only [onBox, crossing, sum_filter, ite_and, ite_sum_zero, swap]

end PolylogExtractors.Mosaic

end

/-! ## A parity comparison after freezing the bundle readings -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
local notation "𝔽" => ZMod 2

variable {κ X Y : Type} [LinearOrder κ] [Fintype X] [Fintype Y] {e f l d : ℕ}
  {p : X → ℝ} {q : Y → ℝ} {P Q H G : Finset κ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[𝔽] Word d}

@[expose] def read (mul : Word f → Word f → Word f) (c : Word (e/2) → Word e → Word f)
    (π : Word f →ₗ[𝔽] Word d) (tag : κ → Word (e/2))
    (a : X → κ → Site e f l) (b : Y → κ → Site e f l)
    (i : κ) (z : X × Y) :=
  π (taggedProduct mul c (tag i) (a z.1 i + b z.2 i))

theorem parity_box (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (nonempty : H.Nonempty) (path : G ⊆ P ∨ G ⊆ Q)
    (half : G.card = (H.card+1)/2) (hw : H.card+1 ≤ 2^(e/2))
    (sub : G ⊆ H) (he : e ≤ 2*f*l) (tag : κ → Word (e/2))
    (a : X → κ → Site e f l) (b : Y → κ → Site e f l)
    (hp : Source p 0) (hq : Source q 0) (M : X × Y → Prop)
    (same : ∀ x x' y y',
      (∀ j ∈ H, (a x j).1 = (a x' j).1) → (∀ j ∈ H, (b y j).1 = (b y' j).1) →
        (M (x,y) ↔ M (x',y')))
    (many : ∀ x y, M (x,y) → G.card ≤ 100 * (G.filter (singleAt tag H (a x) (b y))).card)
    (r : κ → Word d) (hr : ∀ i ∈ H, r i ≠ 0) :
    against (boxTable p q (crossing (cellChecks p a) P Q) (crossing (cellChecks q b) P Q)
      (fun x y => if M (x,y) then
        (((∏ i ∈ H, phase (r i) (read mul c π tag a b i (x,y))) : ℝ) : ℂ) else 0))
      (tagError G.card e) := by
  let β (i : κ) := (Flat.linear (r i)).comp π
  let mask (x : X) (y : Y) := if M (x,y) then (1:ℂ) else 0
  have hh := card_pos.mpr nonempty
  have eq (x : X) (y : Y) (i : κ) : phase (r i) (read mul c π tag a b i (x,y)) =
      sign (β i (taggedProduct mul c (tag i) (a x i + b y i)) = 0) := Fourier.swap _ _
  have h := mask_sites hc (by omega : 1 ≤ G.card) half (by omega) sub (Subset.refl G)
    (by omega) he tag β (fun i hi => pull_nonzero onto (hr i hi)) a b hp hq
    (crossing_cell_caps a hp path) (crossing_cell_caps b hq path) mask
    (fun x y => by unfold mask; split <;> simp)
    (fun x x' y y' ha hb => by simp only [mask,same x x' y y' ha hb])
    (fun x y h => many _ _ (by by_contra hn; exact h (ite_eq_right hn)))
  refine Eq.mp (congrArg (fun F => against (boxTable p q _ _ F) (tagError G.card e)) ?_) h
  funext x y
  by_cases hm : M (x,y)
  · simp only [mask,hm,↓reduceIte,one_mul,Complex.ofReal_prod,eq]
    refine prod_congr rfl fun j _ => ?_
    unfold sign
    split_ifs <;> simp
  simp [mask,hm]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Collisions between two paths with distinct tags on each -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I K : Type} [DecidableEq I] {G H P Q V : Finset I} {tag : I → K}

/-- The candidate for a collision at a site of the chosen path.
This choice depends only on tags. -/
@[expose] def partner (tag : I → K) (H : Finset I) (i : I) :=
  if h : ∃ j ∈ H, j ≠ i ∧ tag j = tag i then h.choose else i

theorem partner_spec {i j : I} (hp : Set.InjOn tag ↑P) (hq : Set.InjOn tag ↑Q)
    (hi : i ∈ P) (sub : H ⊆ P ∪ Q)
    (hj : j ∈ H) (ne : j ≠ i) (eq : tag j = tag i) :
    partner tag H i = j := by
  have inj (k : I) (hk : k ∈ H) (hne : k ≠ i) (he : tag k = tag i) : k ∈ Q :=
    (mem_union.mp (sub hk)).resolve_left fun h => hne (hp h hi he)
  have h : ∃ j ∈ H, j ≠ i ∧ tag j = tag i := ⟨j,hj,ne,eq⟩
  rw [partner,dite_eq_left h]
  exact hq (inj h.choose h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2)
    (inj j hj ne eq) (h.choose_spec.2.2.trans eq.symm)

/-- Each certified collision gives two different discounted sites. -/
theorem double_witness (inj : Set.InjOn tag ↑V) (sub : V ⊆ H)
    (hits : ∀ i ∈ V, partner tag H i ∈ H ∧ partner tag H i ≠ i ∧
      tag (partner tag H i) = tag i) :
    V ∪ V.image (partner tag H) ⊆ H ∧ (V ∪ V.image (partner tag H)).card = 2*V.card := by
  have hd : Disjoint V (V.image (partner tag H)) := by
    apply disjoint_left.mpr
    intro j hj h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (hits i hi).2.1 (inj hj hi (hits i hi).2.2)
  have ht : Set.InjOn (partner tag H) ↑V := by
    intro i hi j hj he
    apply inj hi hj
    rw [← (hits i hi).2.2,he,(hits j hj).2.2]
  refine ⟨union_subset sub ?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (hits i hi).1
  rw [card_union_of_disjoint hd,card_image_of_injOn ht,two_mul]

theorem discount_mul {A : ℝ} {D : I → ℝ} (ha : 1 ≤ A)
    (low : ∀ i, (A⁻¹)^30 ≤ D i) (half : H.card ≤ 2*G.card)
    (sub : V ⊆ H) (many : 198*G.card ≤ 100*V.card)
    (rare : ∀ i ∈ V, A⁻¹ ≤ D i) :
    (A⁻¹)^(3*G.card) ≤ ∏ i ∈ H, D i := by
  have pos := zero_lt_one.trans_le ha
  have le : 30*(H\V).card + V.card ≤ 3*G.card := by
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ha) le).trans ?_
  rw [pow_add,pow_mul,← prod_sdiff sub]
  have hd (i : I) := (by positivity : (0:ℝ) ≤ (A⁻¹)^30).trans (low i)
  refine mul_le_mul ?_ ?_ (by positivity) (prod_nonneg fun i _ => hd i)
  · rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => low i)
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) rare

end PolylogExtractors.Mosaic.Joint

end

/-! ## The address test and its witnesses -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X Y : Type} [DecidableEq I] {G H P Q V : Finset I} {e f l : ℕ}
  {tag : I → Word (e/2)} {a : X → I → Site e f l} {b : Y → I → Site e f l}

/-- Many sites in the chosen half have no partner with the same summed address. -/
@[expose] def loose (G H : Finset I) (tag : I → Word (e/2))
    (a : X → I → Site e f l) (b : Y → I → Site e f l) (z : X × Y) :=
  G.card ≤ 100 * (G.filter (singleAt tag H (a z.1) (b z.2))).card

omit [DecidableEq I] in
theorem loose_same (sub : G ⊆ H) {x x' : X} {y y' : Y}
    (ha : ∀ j ∈ H, (a x j).1 = (a x' j).1)
    (hb : ∀ j ∈ H, (b y j).1 = (b y' j).1) :
    loose G H tag a b (x,y) ↔ loose G H tag a b (x',y') := by
  have eq : G.filter (singleAt tag H (a x) (b y)) = G.filter (singleAt tag H (a x') (b y')) := by
    refine filter_congr fun i hi => ?_
    unfold singleAt
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [ha i (sub hi),hb i (sub hi),ha j hj,hb j hj]
  change G.card ≤ 100 * (G.filter (singleAt tag H (a x) (b y))).card ↔ _
  rw [eq]
  rfl

@[expose] def candidates (tag : I → Word (e/2)) (G H V : Finset I) :=
  V ⊆ G ∧ 99*G.card ≤ 100*V.card ∧
  ∀ i ∈ V, partner tag H i ∈ H ∧ partner tag H i ≠ i ∧ tag (partner tag H i) = tag i

@[expose] def meets (tag : I → Word (e/2)) (H V : Finset I)
    (a b : I → Site e f l) :=
  ∀ i ∈ V, (a (partner tag H i)).1 + (b (partner tag H i)).1 = (a i).1 + (b i).1

theorem not_loose (hp : Set.InjOn tag ↑P) (hq : Set.InjOn tag ↑Q)
    (hp' : G ⊆ P) (sub : H ⊆ P ∪ Q)
    {z : X × Y} (bad : ¬ loose G H tag a b z) :
    ∃ V ∈ G.powerset, candidates tag G H V ∧ meets tag H V (a z.1) (b z.2) := by
  let F := singleAt tag H (a z.1) (b z.2)
  let V := G.filter fun i => ¬ F i
  have hv : V ⊆ G := filter_subset _ _
  have large : 99*G.card ≤ 100*V.card := by
    have h : ¬ G.card ≤ 100*(G.filter F).card := bad
    have hc : (G.filter F).card + V.card = G.card := card_filter_add_card_filter_not F
    omega
  have h (i : I) (hi : i ∈ V) : partner tag H i ∈ H ∧ partner tag H i ≠ i ∧
      tag (partner tag H i) = tag i ∧
      (a z.1 (partner tag H i)).1 + (b z.2 (partner tag H i)).1 =
        (a z.1 i).1 + (b z.2 i).1 := by
    have hn := (mem_filter.mp hi).2
    unfold F singleAt at hn
    push Not at hn
    obtain ⟨j,hj,he,eq,ne⟩ := hn
    rw [partner_spec hp hq (hp' (hv hi)) sub hj ne he]
    exact ⟨hj,ne,he,eq⟩
  refine ⟨V,mem_powerset.mpr hv,⟨hv,large,?_⟩,fun i hi => (h i hi).2.2.2⟩
  exact fun i hi => ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2.1⟩

end PolylogExtractors.Mosaic.Joint

end
