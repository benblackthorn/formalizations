module

public import Cyc22BandEightZeroRepeatCRT
public import Cyc22BandEightZeroRepeatMatrix
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Matrix
open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve (phase phase_ne signal dual inverse_left)
open ZeroRepeat (omittedCols pack signed_inverse positive_signed_wave)

noncomputable section

/-- Original two-frequency minor layer, vanishing at the physical repeated
column key h. No claim that its scalar coefficient in a kernel is nonzero. -/
@[expose] def shortBasis (q : C22ProjectiveRoot) (l r h : K) (x : K) : ℂ :=
  if x = l then phase q (r*h) else if x = r then -phase q (l*h) else 0

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ZeroRepeat
  renaming signal_add_at → signal_add

private theorem signal_scale (q : C22ProjectiveRoot) (s : ℂ) (b : K → ℂ) (v : K) :
    signal q (fun x => s*b x) v = s*signal q b v := by
  simp only [signal,mul_assoc,Finset.mul_sum]

private theorem signal_pair (q : C22ProjectiveRoot) {l r : K} (lr : l ≠ r)
    {b : K → ℂ} (hb : ∀ x, x ∉ ({l,r} : Finset K) → b x = 0) (v : K) :
    signal q b v = b l*phase q (l*v)+b r*phase q (r*v) := by
  classical
  have trim : (∑ x ∈ ({l,r} : Finset K), b x*phase q (x*v)) =
      ∑ x : K, b x*phase q (x*v) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    rw [hb x hx,zero_mul]
  rw [signal,← trim,Finset.sum_insert (by simpa using lr),Finset.sum_singleton]

theorem short_at_shared_zero (q : C22ProjectiveRoot) (a b : K → ℂ) {h : K}
    (plus : signal q a h+signal q b h = 0)
    (minus : signal q a h-signal q b h = 0) :
    signal q a h = 0 ∧ signal q b h = 0 := by
  constructor
  · linear_combination (1/2 : ℂ)*plus+(1/2 : ℂ)*minus
  · linear_combination (1/2 : ℂ)*plus-(1/2 : ℂ)*minus

private theorem short_scalar (q : C22ProjectiveRoot) (l r h : K) (lr : l ≠ r)
    (b : K → ℂ) (hb : ∀ x, x ∉ ({l,r} : Finset K) → b x = 0)
    (zero : signal q b h = 0) :
    ∃ s : ℂ, ∀ x, b x = s*shortBasis q l r h x := by
  classical
  let s := b l/phase q (r*h)
  have hl : b l = s*phase q (r*h) := by
    dsimp [s]
    field_simp [phase_ne q (r*h)]
  have hr : b r = s*(-phase q (l*h)) := by
    rw [signal_pair q lr hb h,hl] at zero
    apply (mul_right_cancel₀ (phase_ne q (r*h)))
    linear_combination zero
  refine ⟨s,?_⟩
  intro x
  by_cases xL : x = l
  · subst x
    simpa [shortBasis] using hl
  by_cases xR : x = r
  · subst x
    simpa [shortBasis,Ne.symm lr] using hr
  · simp [shortBasis,xL,xR,hb x (by simp [xL,xR])]

/-- Four literal long tail columns plus one homogeneous bordered column.
The correction is the inverse-transform 11 times the actual short basis,
not a condition that one of the two coefficients is fixed to one. -/
@[expose] def borderedEntry (q : C22ProjectiveRoot)
    (Z H N : Finset K) (h l r : K) (z : ↥Z) (j : ↥H ⊕ Unit) : ℂ :=
  match j with
  | .inl v => phase q (-(z.val*v.val))
  | .inr _ =>
      (∑ v ∈ N.erase h, 2*signal q (shortBasis q l r h) v * phase q (-(z.val*v))) -
        11*shortBasis q l r h z.val

private theorem omitted_erase (C N : Finset K) (h : K) (hc : h ∈ C) :
    omittedCols C (N.erase h) = omittedCols C N := by
  classical
  ext x
  by_cases e : x = h
  · subst x; simp [omittedCols,hc]
  · simp [omittedCols,e]

private theorem dual_read (q : C22ProjectiveRoot) (C N : Finset K)
    (sep : Disjoint C N) (b tail : K → ℂ) (z : K) :
    dual q (ZeroRepeat.pack q C N b tail) z =
      (∑ v ∈ omittedCols C N, phase q (-(z*v))*tail v) +
      ∑ v ∈ N, 2*signal q b v*phase q (-(z*v)) := by
  classical
  have point (v : K) :
      ZeroRepeat.pack q C N b tail v*phase q (-(z*v)) =
        (if v ∈ omittedCols C N then phase q (-(z*v))*tail v else 0) +
        (if v ∈ N then 2*signal q b v*phase q (-(z*v)) else 0) := by
    by_cases hc : v ∈ C
    · have hn : v ∉ N := fun hn => Finset.disjoint_left.mp sep hc hn
      simp [ZeroRepeat.pack,omittedCols,hc,hn]
    · by_cases hn : v ∈ N <;> simp [ZeroRepeat.pack,omittedCols,hc,hn,mul_comm]
  simp only [dual,point,Finset.sum_add_distrib]
  simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

/-- Exact necessary kernel on actual H plus the homogeneous short scalar.
Only the shared key is erased from N in the inverse sum; the original plus
and minus equations at h are both read first. -/
theorem bordered_kernel_of_original_signed_line
    (q : C22ProjectiveRoot) (X C N : Finset K) (h l r : K) (lr : l ≠ r)
    (shared : C ∩ N = {h}) (a b : K → ℂ)
    (ha : ∀ x, x ∉ X → a x = 0) (hb : ∀ x, x ∉ ({l,r} : Finset K) → b x = 0)
    (sc : ∀ x ∈ C, signal q a x + signal q b x = 0)
    (sn : ∀ x ∈ N, signal q a x - signal q b x = 0)
    (nz : ∃ x, a x ≠ 0 ∨ b x ≠ 0) :
    ∃ g : ↥(omittedCols C N) ⊕ Unit → ℂ,
      (∃ j, g j ≠ 0) ∧
      ∀ z : ↥(Xᶜ), (∑ j, borderedEntry q Xᶜ (omittedCols C N) N h l r z j*g j) = 0 := by
  classical
  have hboth : h ∈ C ∩ N := by rw [shared]; exact Finset.mem_singleton_self _
  obtain ⟨hc,hn⟩ := Finset.mem_inter.mp hboth
  have sep : Disjoint C (N.erase h) := by
    apply Finset.disjoint_left.mpr
    intro v cv nv
    have eq : v = h := Finset.mem_singleton.mp (shared ▸ Finset.mem_inter.mpr
      ⟨cv,(Finset.mem_erase.mp nv).2⟩)
    exact (Finset.mem_erase.mp nv).1 eq
  have zeros := short_at_shared_zero q a b (sc h hc) (sn h hn)
  obtain ⟨s,br⟩ := short_scalar q l r h lr b hb zeros.2
  let tail := signal q (a+b)
  let g : ↥(omittedCols C N) ⊕ Unit → ℂ := Sum.elim (fun x => tail x.val) (fun _ => s)
  have inv := (signed_inverse q X C (N.erase h) sep b tail).mp
    ⟨a,ha,sc,fun v hv => sn v (Finset.mem_erase.mp hv).2,fun _ _ _ => rfl⟩
  refine ⟨g, ?_, ?_⟩
  · by_contra empty
    have s0 : s = 0 := by
      by_contra live
      exact empty ⟨.inr (),live⟩
    have b0 (x : K) : b x = 0 := by rw [br,s0,zero_mul]
    have sg : signal q a = 0 := by
      funext v
      change signal q a v = 0
      have bq : signal q b v = 0 := by simp [signal,b0]
      by_cases vC : v ∈ C
      · simpa only [bq,add_zero] using sc v vC
      by_cases vN : v ∈ N
      · simpa only [bq,sub_zero] using sn v vN
      have ht : v ∈ omittedCols C N := by simp [omittedCols,vC,vN]
      have t0 : tail v = 0 := by
        by_contra live
        exact empty ⟨.inl ⟨v,ht⟩,live⟩
      change signal q (a+b) v = 0 at t0
      rwa [signal_add,bq,add_zero] at t0
    have a0 (x : K) : a x = 0 := by
      have e := inverse_left q a x
      rw [sg] at e
      have exactly : (11 : ℂ)*a x = 0 := e.symm.trans (by simp [dual])
      exact (mul_eq_zero.mp exactly).resolve_left (by norm_num)
    obtain ⟨x,hax | hbx⟩ := nz
    · exact hax (a0 x)
    · exact hbx (b0 x)
  · intro z
    have e := inv z.val (Finset.mem_compl.mp z.property)
    rw [dual_read q C (N.erase h) sep,omitted_erase C N h hc] at e
    have bv : b = fun x => s*shortBasis q l r h x := funext br
    rw [bv] at e
    simp only [signal_scale] at e
    rw [Fintype.sum_sum_type]
    simp only [borderedEntry,g,Sum.elim_inl,Sum.elim_inr,
      Fintype.sum_unique]
    have pair :
        (∑ v ∈ N.erase h, 2*(s*signal q (shortBasis q l r h) v)*phase q (-(z.val*v))) =
        (∑ v ∈ N.erase h, 2*signal q (shortBasis q l r h) v*phase q (-(z.val*v)))*s := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [pair, ← Finset.sum_coe_sort (omittedCols C N)
      (fun v => phase q (-(z.val*v))*tail v)] at e
    linear_combination e

/-- Positivity supplies the actual signed line on both original parities.
This theorem yields a homogeneous kernel; it does not infer reverse Fits. -/
theorem bordered_kernel_of_positive
    (q : C22ProjectiveRoot) {U V : Shore} (positive : (U,V) ∈ positiveSites q 8 8)
    (α β : Fin 2) (h l r : K) (lr : l ≠ r)
    (short : keys U (AdjFold.Twelve.opp α) = {l,r})
    (shared : keys V β ∩ keys V (AdjFold.Twelve.opp β) = {h}) :
    let X := keys U α
    let C := keys V β
    let N := keys V (AdjFold.Twelve.opp β)
    ∃ g : ↥(omittedCols C N) ⊕ Unit → ℂ,
      (∃ j, g j ≠ 0) ∧
      ∀ z : ↥(Xᶜ), (∑ j, borderedEntry q Xᶜ (omittedCols C N) N h l r z j*g j) = 0 := by
  obtain ⟨a,b,ha,hb,sc,sn,nz⟩ := positive_signed_wave q positive α β
  rw [short] at hb
  exact bordered_kernel_of_original_signed_line q _ _ _ h l r lr shared a b ha hb sc sn nz

/-- Any caller-supplied order of the actual five row keys and the tagged
four-plus-one columns yields a zero determinant, still at the same q.
No inference in the opposite direction is made here. -/
theorem bordered_det_zero_of_positive
    (q : C22ProjectiveRoot) {U V : Shore} (positive : (U,V) ∈ positiveSites q 8 8)
    (α β : Fin 2) (h l r : K) (lr : l ≠ r)
    (short : keys U (AdjFold.Twelve.opp α) = {l,r})
    (shared : keys V β ∩ keys V (AdjFold.Twelve.opp β) = {h})
    (row : Fin 5 ≃ ↥((keys U α)ᶜ))
    (col : Fin 5 ≃ (↥(omittedCols (keys V β) (keys V (AdjFold.Twelve.opp β))) ⊕ Unit)) :
    Matrix.det (fun i j : Fin 5 =>
      borderedEntry q _ _ (keys V (AdjFold.Twelve.opp β)) h l r (row i) (col j)) = 0 := by
  obtain ⟨g,⟨j,hj⟩,eq⟩ :=
    bordered_kernel_of_positive q positive α β h l r lr short shared
  let M : Matrix (Fin 5) (Fin 5) ℂ :=
    fun i k => borderedEntry q _ _ (keys V (AdjFold.Twelve.opp β)) h l r (row i) (col k)
  have kernel : M.mulVec (g ∘ col) = M.mulVec 0 := by
    funext i
    rw [Matrix.mulVec_zero]
    change (∑ k, borderedEntry q _ _ (keys V (AdjFold.Twelve.opp β)) h l r
      (row i) (col k)*g (col k)) = 0
    exact (col.sum_comp (fun x => borderedEntry q _ _ (keys V (AdjFold.Twelve.opp β)) h l r
      (row i) x*g x)).trans (eq (row i))
  change M.det = 0
  by_contra hdet
  have k := Matrix.mulVec_injective_of_det_ne_zero hdet kernel
  obtain ⟨d,hd⟩ := col.surjective j
  exact hj (by simpa [Function.comp_apply,hd] using congrFun k d)

private theorem shortBasis_shared_zero (q : C22ProjectiveRoot) (l r h : K) (lr : l ≠ r) :
    signal q (shortBasis q l r h) h=0 := by
  have sup : ∀ x, x ∉ ({l,r} : Finset K) → shortBasis q l r h x=0 := by
    intro x hx
    have hl : x≠l := fun h => hx (by simp [h])
    have hr : x≠r := fun h => hx (by simp [h])
    simp [shortBasis,hl,hr]
  rw [signal_pair q lr sup]
  simp [shortBasis,lr.symm]
  ring

/-- The missing reverse of the bordered inverse, at exactly the same
physical signed line. It restores the shared minus equation using the
actual vanishing of the short basis at h. -/
theorem original_signed_line_of_bordered_kernel
    (q : C22ProjectiveRoot) (X C N : Finset K) (h l r : K) (lr : l ≠ r)
    (shared : C ∩ N={h})
    (g : ↥(omittedCols C N) ⊕ Unit → ℂ)
    (live : ∃ j, g j≠0)
    (eq : ∀ z : ↥(Xᶜ), (∑ j, borderedEntry q Xᶜ (omittedCols C N) N h l r z j*g j)=0) :
    ∃ a b : K → ℂ,
      (∀ x, x ∉ X → a x=0) ∧
      (∀ x, x ∉ ({l,r} : Finset K) → b x=0) ∧
      (∀ x ∈ C, signal q a x+signal q b x=0) ∧
      (∀ x ∈ N, signal q a x-signal q b x=0) ∧
      (∃ x, a x≠0 ∨ b x≠0) := by
  classical
  have hboth : h ∈ C ∩ N := by rw [shared]; exact Finset.mem_singleton_self _
  obtain ⟨hc,hn⟩ := Finset.mem_inter.mp hboth
  have sep : Disjoint C (N.erase h) := by
    apply Finset.disjoint_left.mpr
    intro v cv nv
    have ve : v=h := Finset.mem_singleton.mp (shared ▸ Finset.mem_inter.mpr
      ⟨cv,(Finset.mem_erase.mp nv).2⟩)
    exact (Finset.mem_erase.mp nv).1 ve
  let s := g (.inr ())
  let b : K → ℂ := fun x => s*shortBasis q l r h x
  let tail : K → ℂ := fun v => if hv : v ∈ omittedCols C N then g (.inl ⟨v,hv⟩) else 0
  have short0 : signal q b h=0 := by
    dsimp only [b]
    rw [signal_scale,shortBasis_shared_zero q l r h lr,mul_zero]
  have read (x : K) (hx : x ∉ X) :
      dual q (ZeroRepeat.pack q C (N.erase h) b tail) x=11*b x := by
    let z : ↥(Xᶜ) := ⟨x,Finset.mem_compl.mpr hx⟩
    have ker := eq z
    rw [Fintype.sum_sum_type] at ker
    simp only [borderedEntry,Fintype.sum_unique] at ker
    rw [dual_read q C (N.erase h) sep,omitted_erase C N h hc]
    have tailread : (∑ v ∈ omittedCols C N,phase q (-(x*v))*tail v)=
        ∑ v : ↥(omittedCols C N), phase q (-(x*v.val))*g (.inl v) := by
      -- Keep the dependent witness of actual membership in H.
      rw [← Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro v _
      simp [tail,v.property]
    have termread :
        (∑ v ∈ N.erase h,2*signal q b v*phase q (-(x*v))) =
        (∑ v ∈ N.erase h,2*signal q (shortBasis q l r h) v*phase q (-(x*v)))*s := by
      simp only [b,signal_scale,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [tailread,termread]
    change (∑ v : ↥(omittedCols C N), phase q (-(x*v.val))*g (.inl v)) +
      (∑ v ∈ N.erase h,2*signal q (shortBasis q l r h) v*phase q (-(x*v)))*s =
      11*(s*shortBasis q l r h x)
    change (∑ v : ↥(omittedCols C N), phase q (-(x*v.val))*g (.inl v))+
      ((∑ v ∈ N.erase h,2*signal q (shortBasis q l r h) v*phase q (-(x*v)))-
        11*shortBasis q l r h x)*s=0 at ker
    linear_combination ker
  obtain ⟨a,ha,sc,sn,st⟩ := (signed_inverse q X C (N.erase h) sep b tail).mpr read
  refine ⟨a,b,ha,?_,sc,?_,?_⟩
  · intro x hx
    have hl : x≠l := fun h => hx (by simp [h])
    have hr : x≠r := fun h => hx (by simp [h])
    simp [b,shortBasis,hl,hr]
  · intro v nv
    by_cases vh : v=h
    · subst v
      have aa := sc h hc
      rw [short0,add_zero] at aa
      simpa only [short0,sub_zero] using aa
    · exact sn v (Finset.mem_erase.mpr ⟨vh,nv⟩)
  · by_contra empty
    have a0 (x : K) : a x=0 := by
      by_contra v; exact empty ⟨x,Or.inl v⟩
    have b0 (x : K) : b x=0 := by
      by_contra v; exact empty ⟨x,Or.inr v⟩
    have s0 : s=0 := by
      have t := b0 l
      simp only [b,shortBasis,ite_true] at t
      exact (mul_eq_zero.mp t).resolve_right (phase_ne q _)
    obtain ⟨j,nj⟩ := live
    rcases j with v | u
    · have av : v.val ∉ C ∧ v.val ∉ N := by
        simpa only [omittedCols,Finset.mem_compl,Finset.mem_union,not_or] using v.property
      have e := st v.val av.1 (fun h => av.2 (Finset.mem_of_mem_erase h))
      have r : tail v.val=g (.inl v) := by simp [tail,v.property]
      rw [r] at e
      apply nj
      rw [← e]
      simp [signal,a0,b0]
    · cases u
      exact nj s0

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
