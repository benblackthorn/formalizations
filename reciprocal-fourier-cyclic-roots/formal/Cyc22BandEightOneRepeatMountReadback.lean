module

import Cyc22PaleyFourRadius
public import Cyc22BandEightOneRepeatMountParameters

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming fourRay → halfGapRep

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
local notation "keyResidue" => AdjFold.Twelve.residue

open scoped BigOperators
open AdjFold.Twelve (opp site parity residue parity_site residue_site opp_ne)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Read the actual two parity layers of the mounted physical shore. -/
private theorem read_layer (e f : Fin 2) (ne : e ≠ f) (A B : Finset K) :
    keys (A.image (site e) ∪ B.image (site f)) e = A := by
  classical
  ext x
  constructor
  · intro h
    have m : site e x ∈ A.image (site e) ∪ B.image (site f) := mem_keys.mp h
    rcases Finset.mem_union.mp m with left | right
    · obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp left
      have k : u = x := by simpa only [residue_site] using congrArg keyResidue eq
      exact k ▸ hu
    · obtain ⟨u,_,eq⟩ := Finset.mem_image.mp right
      have impossible : f = e := by simpa only [parity_site] using congrArg parity eq
      exact (ne impossible.symm).elim
  · intro hx
    exact mem_keys.mpr (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨x,hx,rfl⟩))

theorem mountLayers_major_read (e : Fin 2) (A B : Finset K) :
    keys (mountRepeatLayers e A B) e = A :=
  read_layer e (opp e) (opp_ne e).symm A B

theorem mountLayers_minor_read (e : Fin 2) (A B : Finset K) :
    keys (mountRepeatLayers e A B) (opp e) = B := by
  unfold mountRepeatLayers
  rw [Finset.union_comm]
  exact read_layer (opp e) e (opp_ne e) B A

theorem mountAffine_injective (c : K) (b : Fin 5) :
    Function.Injective (mountRepeatAffine c b) := by
  have bn : ∀ i : Fin 5, halfGapRep i ≠ 0 := by decide
  intro x y eq
  change c+halfGapRep b*x = c+halfGapRep b*y at eq
  exact mul_left_cancel₀ (bn b) (add_left_cancel eq)

theorem mountAffine_image_inj (c : K) (b : Fin 5) :
    Function.Injective (fun A : Finset K => A.image (mountRepeatAffine c b)) := by
  classical
  intro S T eq
  change S.image (mountRepeatAffine c b) = T.image (mountRepeatAffine c b) at eq
  ext x
  constructor
  · intro hs
    have yes : mountRepeatAffine c b x ∈ T.image (mountRepeatAffine c b) :=
      eq ▸ Finset.mem_image.mpr ⟨x,hs,rfl⟩
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp yes
    exact (mountAffine_injective c b he) ▸ hy
  · intro ht
    have yes : mountRepeatAffine c b x ∈ S.image (mountRepeatAffine c b) :=
      eq.symm ▸ Finset.mem_image.mpr ⟨x,ht,rfl⟩
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp yes
    exact (mountAffine_injective c b he) ▸ hy

theorem chart_geometry {A : OneRepeatNormalizedChart} (accepted : A ∈ normalizedOneRepeatAccepted) :
    (A.Zᶜ).card = 6 ∧ A.C.card = 5 ∧ A.N.card = 3 ∧
      A.C ∩ A.N = {A.h} ∧ A.N.erase A.h = {-1,1} ∧ A.H = (A.C ∪ A.N)ᶜ := by
  let law (B : OneRepeatNormalizedChart) :=
    (B.Zᶜ).card = 6 ∧ B.C.card = 5 ∧ B.N.card = 3 ∧
      B.C ∩ B.N = {B.h} ∧ B.N.erase B.h = {-1,1} ∧ B.H = (B.C ∪ B.N)ᶜ
  have readback : normalizedOneRepeatAccepted.filter law = normalizedOneRepeatAccepted := by
    decide +kernel
  have h : A ∈ normalizedOneRepeatAccepted.filter law := readback.symm ▸ accepted
  exact (Finset.mem_filter.mp h).2

private theorem affine_pair (c : K) (b : Fin 5) :
    (({-1,1} : Finset K).image (mountRepeatAffine c b)) =
      {c-halfGapRep b,c+halfGapRep b} := by
  rw [Finset.image_insert,Finset.image_singleton]
  simp [mountRepeatAffine,sub_eq_add_neg]

private theorem affine_endpoints_ne (c : K) (b : Fin 5) :
    c-halfGapRep b ≠ c+halfGapRep b := by
  have e : mountRepeatAffine c b (-1) ≠ mountRepeatAffine c b 1 :=
    (mountAffine_injective c b).ne (by decide : (-1 : K) ≠ 1)
  simpa [mountRepeatAffine,sub_eq_add_neg] using e

/-- A physical unordered pair determines its center and its unique
canonical unsigned half gap. Opposite representatives never coexist. -/
theorem mountAffine_pair_eq (c c' : K) (b b' : Fin 5)
    (eq : (({-1,1} : Finset K).image (mountRepeatAffine c b)) =
      ({-1,1} : Finset K).image (mountRepeatAffine c' b')) :
    c = c' ∧ b = b' := by
  rw [affine_pair,affine_pair] at eq
  have summed := congrArg (fun S : Finset K => ∑ x ∈ S,x) eq
  simp [affine_endpoints_ne c b,affine_endpoints_ne c' b'] at summed
  have cent : c = c' := by
    have h2 : (2 : K) ≠ 0 := by decide
    apply mul_left_cancel₀ h2
    linear_combination summed
  subst c'
  have present : c-halfGapRep b ∈ ({c-halfGapRep b',c+halfGapRep b'} : Finset K) :=
    eq ▸ Finset.mem_insert_self _ _
  have signs : halfGapRep b = halfGapRep b' ∨ halfGapRep b = -halfGapRep b' := by
    rcases Finset.mem_insert.mp present with h | h
    · left
      linear_combination -h
    · right
      have r := Finset.mem_singleton.mp h
      linear_combination -r
  have unique : ∀ i j : Fin 5,
      (halfGapRep i = halfGapRep j ∨ halfGapRep i = -halfGapRep j) → i = j := by decide
  exact ⟨rfl,unique b b' signs⟩

/-- A finite parity choice is determined by the larger layer size.
The smaller layer cannot be assigned the majority tag. -/
theorem mountLayers_same_orientation {α β : Fin 2} {X Y Z W : Finset K}
    (e : mountRepeatLayers α X Y = mountRepeatLayers β Z W)
    (dist : X.card ≠ W.card) : α = β := by
  by_contra ne
  have p : α = opp β := by
    fin_cases α <;> fin_cases β <;> simp_all [show opp (0 : Fin 2) = 1 by decide,
      show opp (1 : Fin 2) = 0 by decide]
  have comp := congrArg (fun S => keys S α) e
  rw [mountLayers_major_read,p,mountLayers_minor_read] at comp
  exact dist (congrArg Finset.card comp)

/-- An injective affine mounting commutes with deleting the physical
repeat; tags are already retained separately by the parity readers. -/
theorem mountAffine_image_erase (c : K) (b : Fin 5) (N : Finset K) (h : K) :
    (N.erase h).image (mountRepeatAffine c b) =
      (N.image (mountRepeatAffine c b)).erase (mountRepeatAffine c b h) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hn,inside⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_erase.mpr ⟨(mountAffine_injective c b).ne hn,
      Finset.mem_image.mpr ⟨v,inside,rfl⟩⟩
  · intro hx
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr
      ⟨fun e => hne (congrArg (mountRepeatAffine c b) e),hv⟩,rfl⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
