module

public import BHFifthLetters
public import BHP12ClockTotal

import BHP12ClockKernel

/-! Local projections of the stationary kernel are pairwise independent.
We realize a chosen action at one site, offset its tag at a third site,
and leave the other marked site unchanged. -/

public section

namespace Butson.Fifth.Clocks

open DirectionLaw.Exceptional DirectionLaw.Exceptional.Clock DirectionLaw.Exceptional.Words
open DirectionLaw.Exceptional.Words.Sync DirectionLaw.Exceptional.PowerTrace

open DirectionLaw.Exceptional.Isolation

/-- Stationary words in the faithful record group. -/
abbrev Still := ↥shift.ker

/-- The pair of local maps at a clock site. -/
@[expose] def site (x : Still) (i : F) : Pair := x.val.body i

private abbrev Label := Fin 4 × Q

private def index (d : F) : Fin 4 :=
  ⟨(d.val - 1) % 4, Nat.mod_lt _ (by decide)⟩

private def pair (t : Label) : Pair :=
  (fun d => if d = 0 then 0 else ray (Isolation.turn t.2.1 (index d)) (ray t.1 1),
   parity t.2.2)

private theorem distinguish : Function.Injective pair := by
  have read : ∀ a b : Fin 4, ∀ c d : Phase, (pair (a,c,0)).1 1 = (pair (b,d,0)).1 1 →
      (pair (a,c,0)).1 2 = (pair (b,d,0)).1 2 → a = b ∧ c = d := by decide
  have last : ∀ u v : Bit, parity u 1 = parity v 1 → u = v := by decide
  rintro ⟨a,c,u⟩ ⟨b,d,v⟩ h
  have k := read a b c d (congrArg (fun t => t.1 1) h) (congrArg (fun t => t.1 2) h)
  exact Prod.ext k.1 (Prod.ext k.2 (last u v (congrArg (fun t => t.2 1) h)))

private theorem describe {x : Box} {q : F → Q} (hq : Tagged x q) (i : F) (v : Fin 4)
    (hv : (x i).1 1 = ray v 1) : x i = pair (v,q i) := by
  refine Prod.ext (funext fun d => ?_) (funext (hq.2 i))
  change (x i).1 d = if d = 0 then 0 else ray (Isolation.turn (q i).1 (index d)) (ray v 1)
  by_cases hd : d = 0
  · subst d
    have fix : ∀ c : Phase, ∀ e : F, e = ray (Isolation.turn c 1) e → e = 0 := by decide
    exact fix (q i).1 _ (hq.1 i 1 0)
  · have atOne : ∀ e : F, e ≠ 0 → ray (index e) 1 = e := by decide
    rw [ite_eq_right hd, ← hv, ← hq.1 i (index d) 1, atOne d hd]

private theorem realize (i j : F) (hij : i ≠ j) (t : Label) :
    ∃ x : Still, site x i = pair t ∧ site x j = (id,id) := by
  have third : ∀ i j : F, ∃ k : F, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k,hik,hjk⟩ := third i j
  let offset (i k : F) (b : Q) := fun r : F => if r = i then b else if r = k then -b else 0
  have cancel : ∀ i k : F, i ≠ k → ∀ b, sum5 (offset i k b) = zeroQ := by
    unfold offset
    decide
  let q := offset i k t.2
  obtain ⟨x,hx,hq⟩ := (exact_sum q).mpr (cancel i k hik t.2)
  have transitive : ∀ d : F, d ≠ 0 → ∀ v : Fin 4, ∃ u, ray u d = ray v 1 := by decide
  obtain ⟨u,hu⟩ := transitive _ (live_image (s := 0) (x := x) hx i) t.1
  obtain ⟨w,hw⟩ := transitive _ (live_image (s := 0) (x := x) hx j) 0
  let v := fun r : F => if r = i then u else w
  let y := Isolation.mul (load v) x
  have hy : K y := closed (load_word v) hx
  have tagged : Tagged y q := by
    have h := tagged_mul (load_tag v) hq
    have add : ∀ b : Q, plus zeroQ b = b := by decide
    simpa only [add] using h
  refine ⟨⟨⟨0,y,hy⟩,(in_kernel _).mpr rfl⟩, ?_, ?_⟩
  · have ei := describe tagged i t.1 (by simpa [y, Isolation.mul, load, v] using hu)
    rw [show q i = t.2 by simp [q, offset]] at ei
    exact ei
  · have ej := describe tagged j 0 (by simpa [y, Isolation.mul, load, v, hij.symm] using hw)
    rw [show q j = zeroQ by simp [q, offset, hij.symm, hjk]; rfl] at ej
    have unit : pair (0,zeroQ) = (id,id) := by
      exact Prod.ext (funext (by decide)) (funext (by decide))
    exact ej.trans unit

private theorem scope (x : Still) (i : F) : ∃ t, site x i = pair t := by
  obtain ⟨q,hq,_⟩ := profile x.val.valid
  have atOne : ∀ e : F, e ≠ 0 → ray (index e) 1 = e := by decide
  exact ⟨_, describe hq i _ (atOne _ (live_image x.val.valid i)).symm⟩

private theorem at_product (x y : Still) (i : F) :
    site (x*y) i = ((site x i).1 ∘ (site y i).1, (site x i).2 ∘ (site y i).2) := by
  change cross y.val.travel x.val.body y.val.body i = _
  rw [(in_kernel _).mp y.property]
  simp only [cross, sub_zero, site]
  rfl

private theorem cancel_right (x y z : Still) (i : F)
    (e : site (x*z) i = site (y*z) i) : site x i = site y i := by
  have h : site (x*z*z⁻¹) i = site (y*z*z⁻¹) i := by rw [at_product, e, ← at_product]
  simpa only [mul_inv_cancel_right] using h

private theorem moments :
    (∑ t : Label, score (pair t)) = 24 * 44 ∧
    (∑ t : Label, score (pair t) ^ 2) = 24 * 2256 := by decide


/-- The finite synchronized group has the certified order in `all_sizes`. -/
noncomputable scoped instance finiteRecords : Fintype G := by
  let _ : Finite G := Nat.finite_of_card_ne_zero (by rw [exact_size]; decide)
  exact Fintype.ofFinite G

/-- Stationarity is decidable by displacement. -/
scoped instance decideStill (x : G) : Decidable (x ∈ shift.ker) :=
  decidable_of_iff (x.travel = 0) (in_kernel x).symm

private theorem average (i j : F) (hij : i ≠ j)
    (w f : Pair → ℕ) (m : ℕ) (hw : (∑ t : Label, w (pair t)) = 24*m) :
    (∑ z : Still, w (site z i) * f (site z j)) = m * ∑ z : Still, f (site z j) := by
  classical
  choose y hy hk using realize i j hij
  let c := fun z : Still => w (site z i) * f (site z j)
  have by_word (t : Label) : (∑ z : Still, c (y t * z)) = ∑ z, c z :=
    Equiv.sum_comp (Equiv.mulLeft (y t)) c
  have by_site (z : Still) : (∑ t : Label, c (y t * z)) = 24*m * f (site z j) := by
    choose l hl using fun t : Label => scope (y t * z) i
    have inj : Function.Injective l := by
      intro s t e
      apply distinguish
      rw [← hy, ← hy]
      apply cancel_right _ _ z
      rw [hl, hl, e]
    let perm := Equiv.ofBijective l
       ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
    have perm_sum : (∑ t, w (pair (l t))) = ∑ t, w (pair t) :=
      Equiv.sum_comp perm fun t => w (pair t)
    have same (t) : site (y t * z) j = site z j := by rw [at_product, hk]; rfl
    simp only [c, hl, same, ← Finset.sum_mul, perm_sum, hw]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 24 by decide)
  have card : Fintype.card Label = 24 := by decide
  calc
    _ = ∑ t : Label, ∑ z : Still, c (y t * z) := by
      simp only [by_word, Finset.sum_const, Finset.card_univ, card, smul_eq_mul]
      rfl
    _ = _ := by rw [Finset.sum_comm]; simp only [by_site, ← Finset.mul_sum, mul_assoc]

/-- The first two moments of a single local contribution. -/
theorem site_moments (i : F) :
    (∑ z : Still, score (site z i)) = 44 * Fintype.card Still ∧
    (∑ z : Still, score (site z i) ^ 2) = 2256 * Fintype.card Still := by
  obtain ⟨j,hj⟩ := (by decide : ∀ i : F, ∃ j : F, i ≠ j) i
  constructor
  · simpa using average i j hj score (fun _ => 1) _ moments.1
  · simpa using average i j hj (fun t => score t ^ 2) (fun _ => 1) _ moments.2

/-- Distinct clock sites are independent for the two-point statistic. -/
theorem mixed {i j : F} (hij : i ≠ j) :
    (∑ z : Still, score (site z i) * score (site z j)) = 44 * (44 * Fintype.card Still) := by
  rw [average i j hij score score _ moments.1, (site_moments j).1]

end Butson.Fifth.Clocks
