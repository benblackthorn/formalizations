module

public import Cyc22W8DisjointNativeGrades

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open AdjFold.Twelve (opp)
open ZeroRepeat (omittedCols inverseEvaluationRoot_primitive)
open RF.Central11.CoefficientSaturation
open scoped BigOperators
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private def w8FixedWeight (u : Fin 4) (v : K) : K :=
  v*(∏ i : Fin 4,(v-fixedLabel u i))

/-- The small, explicit scalar equation on each fixed column type.
No physical chart or determinant is decided. The zero-key case u=2
is excluded by the separate actual omitted/shared disjointness. -/
private theorem w8_fixed_weight_pair (u : Fin 4) (b c : K)
    (notTwo : u≠2) (hb : b≠0) (hc : c≠0) (ne : b≠c)
    (avb : ∀ i, b≠fixedLabel u i) (avc : ∀ i,c≠fixedLabel u i)
    (sum : w8FixedWeight u b+w8FixedWeight u c=0) :
    (u.val<2 ∧ b+c=0) ∨
      (u=0 ∧ ((b=3 ∧ c=5) ∨ (b=5 ∧ c=3) ∨
        (b= -3 ∧ c= -5) ∨ (b= -5 ∧ c= -3))) ∨
      (u=3 ∧ ((b=4 ∧ c=8) ∨ (b=8 ∧ c=4))) := by
  have gate : ∀ (b c : K), u≠2 → b≠0 → c≠0 → b≠c →
      (∀ i,b≠fixedLabel u i) → (∀ i,c≠fixedLabel u i) →
      w8FixedWeight u b+w8FixedWeight u c=0 →
      (u.val<2 ∧ b+c=0) ∨
        (u=0 ∧ ((b=3 ∧ c=5) ∨ (b=5 ∧ c=3) ∨
          (b= -3 ∧ c= -5) ∨ (b= -5 ∧ c= -3))) ∨
        (u=3 ∧ ((b=4 ∧ c=8) ∨ (b=8 ∧ c=4))) := by
    fin_cases u <;> decide
  exact gate b c notTwo hb hc ne avb avc sum

private theorem w8_disjoint_moment_gate (k : Fin 8) (h : K) (ks : k.val<4)
    (e : (∑ x∈w8DisjointRow k,x^2)*h=h) : h=0 ∨ k=2 := by
  have gate : ∀ h : K,k.val<4 →
      (∑ x∈w8DisjointRow k,x^2)*h=h → h=0 ∨ k=2 := by
    fin_cases k <;> decide
  exact gate h ks e

private theorem accepted_coordinates (Z : Finset K) (t : K) (H : Finset K) :
    (⟨Z,t,H⟩ : OneRepeatNormalizedChart) ∈ normalizedOneRepeatAccepted ↔
      ∃ B : ↥normalizedOneRepeatAccepted, B.val.Z = Z ∧ B.val.h = t ∧ B.val.H = H := by
  constructor
  · intro h
    exact ⟨⟨⟨Z,t,H⟩,h⟩,rfl,rfl,rfl⟩
  · rintro ⟨B,hZ,ht,hH⟩
    rw [← hZ,← ht,← hH]
    exact B.property

/-- Literal lookup solely in the accepted 26-name target after the
symmetric column shape and zero repeat center have been proved. -/
private theorem w8_disjoint_zero_center_table (k : Fin 8) (u : Fin 4) (n : K)
    (ks : k.val<4) (us : u.val<2) (hn : n≠0)
    (avoid : ∀ i, n*fixedLabel u i≠1 ∧ n*fixedLabel u i≠ -1) :
    (⟨w8DisjointRow k,0,Finset.univ.image
      (fun i : Fin 4 => n*fixedLabel u i)⟩ : OneRepeatNormalizedChart) ∈
      normalizedOneRepeatAccepted := by
  have gate : ∀ n : K,k.val<4 → u.val<2 → n≠0 →
      (∀ i,n*fixedLabel u i≠1 ∧ n*fixedLabel u i≠ -1) →
      (⟨w8DisjointRow k,0,Finset.univ.image
        (fun i : Fin 4 => n*fixedLabel u i)⟩ : OneRepeatNormalizedChart) ∈
        normalizedOneRepeatAccepted := by
    simp only [accepted_coordinates]
    fin_cases k <;> fin_cases u <;> decide +kernel
  exact gate n ks us hn avoid

/-- The exceptional scalar pair has difference ±2 in the normalized
coordinates. Hence its only possible scale is ±1 and its center ±4. -/
private theorem w8_b3_scalar_restore (n h : K) (hn : n≠0)
    (pair : let b := (-1-h)/n; let c := (1-h)/n
      (b=3 ∧ c=5) ∨ (b=5 ∧ c=3) ∨
      (b= -3 ∧ c= -5) ∨ (b= -5 ∧ c= -3)) :
    (n=1 ∨ n= -1) ∧ (h=4 ∨ h= -4) := by
  have gate : ∀ n h : K,n≠0 →
      (let b := (-1-h)/n; let c := (1-h)/n
        (b=3 ∧ c=5) ∨ (b=5 ∧ c=3) ∨
        (b= -3 ∧ c= -5) ∨ (b= -5 ∧ c= -3)) →
      (n=1 ∨ n= -1) ∧ (h=4 ∨ h= -4) := by
    have inverse (x : K) : x⁻¹ = x^9 := by
      by_cases hx : x = 0
      · simp [hx]
      exact inv_eq_of_mul_eq_one_right
        ((by decide : ∀ z : K, z ≠ 0 → z * z^9 = 1) x hx)
    simp only [div_eq_mul_inv,inverse]
    decide
  exact gate n h hn pair

/-- Exact native normalized shape acceptance: the cofactor parity stage
and genuine two leading coefficient reads suffice. No old generated
screen or normalized determinant population is used. -/
theorem w8_disjoint_analytic_accept {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {A : OneRepeatNormalizedChart} (dom : A ∈ oneRepeatNormalizedCharts)
    (zero : A.circularIntegerZero)
    (moment : (∑ x∈A.Z,x^2)*((∑ x∈A.H,x)/4)=A.h)
    (leading : (-1-A.h)*(∏ x∈A.H,(-1-x))+
      (1-A.h)*(∏ x∈A.H,(1-x))=0) :
    A ∈ normalizedOneRepeatAccepted := by
  classical
  obtain ⟨k,u,n,hn,ks,us,zread,hread⟩ := w8_disjoint_chart_parity_shape hw dom zero
  have fixedInj : Function.Injective (fixedLabel u) := by
    fin_cases u <;> decide
  have fi : Function.Injective (fun i : Fin 4 => n*fixedLabel u i+A.h) := by
    intro i j eq
    apply fixedInj
    exact mul_left_cancel₀ hn (add_right_cancel eq)
  have hsum : (∑ x∈A.H,x)/4=A.h := by
    rw [hread,Finset.sum_image fi.injOn]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,w8_fixed_labels_sum,mul_zero,zero_add]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [(by decide : (4 : K) ≠ 0)]; ring
  rw [zread,hsum] at moment
  have center := w8_disjoint_moment_gate k A.h ks moment
  have noH (i : Fin 4) :
      n*fixedLabel u i+A.h ≠ (1 : K) ∧
      n*fixedLabel u i+A.h ≠ (-1 : K) ∧
      n*fixedLabel u i+A.h ≠ A.h := by
    have m : n*fixedLabel u i+A.h ∈ A.H := by
      rw [hread]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    simpa only [show (10 : K)= -1 by decide] using (normalized_chart_cases dom).2.2 _ m
  have notTwo : u≠2 := by
    intro e
    subst u
    exact (noH 0).2.2 (by
      rw [show fixedLabel 2 0=0 by decide,mul_zero,zero_add])
  have hmem := (normalized_chart_cases dom).2.1
  rw [normalizedFreeKeys_literal] at hmem
  have hne1 : A.h≠1 := by
    intro e
    rw [e] at hmem
    exact (by decide : (1 : K)∉({0,2,3,4,5,6,7,8,9} : Finset K)) hmem
  have hneL : A.h≠ -1 := by
    intro e
    rw [e] at hmem
    exact (by decide : (-1 : K)∉({0,2,3,4,5,6,7,8,9} : Finset K)) hmem
  let b := (-1-A.h)/n
  let c := (1-A.h)/n
  have br : n*b= -1-A.h := by rw [mul_comm]; exact div_mul_cancel₀ _ hn
  have cr : n*c=1-A.h := by rw [mul_comm]; exact div_mul_cancel₀ _ hn
  have bn : b≠0 := by
    intro e
    rw [e,mul_zero] at br
    exact hneL (by linear_combination br)
  have cn : c≠0 := by
    intro e
    rw [e,mul_zero] at cr
    exact hne1 (by linear_combination cr)
  have bcn : b≠c := by
    intro e
    rw [e,cr] at br
    exact (by decide : (2 : K)≠0) (by linear_combination br)
  have bavoid (i : Fin 4) : b≠fixedLabel u i := by
    intro eq
    rw [eq] at br
    exact (noH i).2.1 (by linear_combination br)
  have cavoid (i : Fin 4) : c≠fixedLabel u i := by
    intro eq
    rw [eq] at cr
    exact (noH i).1 (by linear_combination cr)
  have weight (v x : K) (rd : n*x=v-A.h) :
      (v-A.h)*(∏ t∈A.H,(v-t))=n^5*w8FixedWeight u x := by
    have diff (i : Fin 4) : v-(n*fixedLabel u i+A.h)=n*(x-fixedLabel u i) := by
      linear_combination -rd
    rw [hread,Finset.prod_image fi.injOn,← rd]
    simp only [w8FixedWeight,Fin.prod_univ_four]
    rw [diff 0,diff 1,diff 2,diff 3]
    ring
  rw [weight (-1) b br,weight 1 c cr,← mul_add] at leading
  have sum := (mul_eq_zero.mp leading).resolve_left (pow_ne_zero _ hn)
  rcases w8_fixed_weight_pair u b c notTwo bn cn bcn bavoid cavoid sum with
    ⟨sym,oppPair⟩ | ⟨uid,pair⟩ | ⟨uid,pair⟩
  · have h0 : A.h=0 := by
      have e : (2 : K)*A.h=0 := by
        linear_combination br+cr-n*oppPair
      exact (mul_eq_zero.mp e).resolve_left (by decide)
    have table := w8_disjoint_zero_center_table k u n ks sym hn (fun i => by
      constructor
      · simpa only [h0,add_zero] using (noH i).1
      · simpa only [h0,add_zero] using (noH i).2.1)
    have eqA : A = ⟨w8DisjointRow k,0,Finset.univ.image
        (fun i : Fin 4 => n*fixedLabel u i)⟩ := by
      simp only [h0,add_zero] at hread
      cases A
      simp only [OneRepeatNormalizedChart.mk.injEq]
      exact ⟨zread,h0,hread⟩
    rw [eqA]
    exact table
  · have nh := w8_b3_scalar_restore n A.h hn pair
    have hnon : A.h≠0 := by
      rcases nh.2 with h | h <;> rw [h] <;> decide
    have kid := center.resolve_left hnon
    have table : (⟨w8DisjointRow k,A.h,Finset.univ.image
        (fun i : Fin 4 => n*fixedLabel u i+A.h)⟩ : OneRepeatNormalizedChart) ∈
        normalizedOneRepeatAccepted := by
      rw [kid,uid]
      rcases nh.1 with hn' | hn' <;> rcases nh.2 with hh | hh <;>
        rw [hn',hh,accepted_coordinates] <;> decide +kernel
    have eqA : A=⟨w8DisjointRow k,A.h,Finset.univ.image
        (fun i : Fin 4 => n*fixedLabel u i+A.h)⟩ := by
      cases A
      simp only [OneRepeatNormalizedChart.mk.injEq]
      exact ⟨zread,trivial,hread⟩
    rw [eqA]
    exact table
  · have kid : k=3 := us.resolve_left (by rw [uid]; decide)
    have h0 : A.h=0 := by
      rcases center with z | clash
      · exact z
      · exact False.elim ((by decide : (3 : Fin 8)≠2) (kid.symm.trans clash))
    have sum0 : b+c=0 := by
      have e : n*(b+c)=n*0 := by
        rw [mul_add,br,cr,h0]
        ring
      exact mul_left_cancel₀ hn e
    rcases pair with ⟨bl,cl⟩ | ⟨bl,cl⟩
    · rw [bl,cl] at sum0
      exact False.elim ((by decide : (4 : K)+8≠0) sum0)
    · rw [bl,cl] at sum0
      exact False.elim ((by decide : (8 : K)+4≠0) sum0)

/-- All actual physical instances in this disjoint-row branch use their
original endpoint normalization and the actual same-q coefficient proof. -/
theorem NativeLabels.w8_disjoint_native_accepted
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (q : C22ProjectiveRoot) (positive : (U,V) ∈ positiveSites q 8 8)
    (shared : keys V β ∩ keys V (opp β) = {h}) (major : (keys U α).card = 6)
    (disjointRows : Disjoint (keys U α) (keys U (opp α))) :
    let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
    let T := oneRepeatEndpointNormalize (L.e 0).val (L.e 1).val
    (⟨((keys U α)ᶜ).image R,T h,
      (omittedCols (keys V β) (keys V (opp β))).image T⟩ :
        OneRepeatNormalizedChart) ∈ normalizedOneRepeatAccepted := by
  obtain ⟨moment,lead⟩ := L.w8_disjoint_native_grades q positive shared
  exact w8_disjoint_analytic_accept (inverseEvaluationRoot_primitive q)
    (L.normalized_one_repeat_mem q positive shared major disjointRows)
    (L.positive_circularIntegerZero q positive shared) moment lead

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
end
