module

import Cyc22LiveMove
public import Cyc22L198MaskDual

public section

open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Cyc22.LengthInterface (coeff subFourier wave ExactSupport Lines freqZeros Live roster)
open Cyc22.LengthInterface.Erasure.Moving
  (fwd reflected reflectedComplement wave_inverse wave_reverse wave_read u0)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags (K dim read_rank)
open CompareAtlas (primitive)
noncomputable section
variable {I V : Finset G} {w h : Vec} {d : Weight}

theorem primal_axis (hw : w ∈ K zeta I V) (nw : w ≠ 0) :
    dim zeta I V = 1 ↔
    ∀ x : Vec, commonZero (address (I,V)) x →
      ∃ a : ℂ, ∀ i : G, x i = a * F w i := by
  rw [kernel_line hw nw]
  constructor
  · intro line x hx
    have hit : R x ∈ K zeta I V :=
      common_iff.mp (by rwa [FR])
    obtain ⟨a, eq⟩ := line _ hit
    have d : x = a • F w := by
      calc
        _ = F (R x) := (FR _).symm
        _ = _ := by rw [eq, F_smul]
    exact ⟨a,congrFun d⟩
  intro line v hv
  obtain ⟨a, eq⟩ := line (F v) (common_iff.mpr hv)
  refine ⟨a, F_inj ?_⟩
  rw [F_smul]
  exact funext eq

theorem dual_axis (hh : h ∈ K zeta V I) (nh : h ≠ 0) :
    dim zeta V I = 1 ↔
    ∀ d : Weight, dependence d →
      (∀ m : Mark, ¬selected (address (I,V)) m → d m = 0) →
      ∃ a : ℂ, ∀ m : Mark, d m = a * covector h m := by
  rw [kernel_line hh nh]
  constructor
  · intro line d dep off
    have hit : leftPart d ∈ K zeta V I := by
      apply dual_mem_iff.mp
      rw [← determined dep]
      exact off
    obtain ⟨a,e⟩ := line _ hit
    have eq : d = a • covector h := by
      calc
        _ = covector (leftPart d) := determined dep
        _ = _ := by rw [e,covector_smul]
    exact ⟨a,congrFun eq⟩
  intro line v hv
  obtain ⟨a,eq⟩ := line _ (is_relation v) (dual_mem_iff.mpr hv)
  exact ⟨a, funext fun i => eq (.inl i)⟩

theorem from_circuit (c : circuitPoint (address (I,V))) : Live zeta I V := by
  rcases c with ⟨_,bal,⟨x,nx,zx,lx⟩,⟨d,nd,sd,dep,ld⟩⟩
  obtain ⟨w,rfl⟩ : ∃ w, x = F w := ⟨R x,(FR x).symm⟩
  obtain ⟨h,rfl⟩ : ∃ h, d = covector h := ⟨leftPart d, determined dep⟩
  have hw : w ∈ K zeta I V :=
    common_iff.mp fun m hm => (zx m).mpr hm
  have hh : h ∈ K zeta V I := by
    apply dual_mem_iff.mp
    intro m absent
    by_contra ne
    exact absent ((sd m).mp ne)
  have nw : w ≠ 0 := fun e => nx ((congrArg F e).trans F_zero)
  have nh : h ≠ 0 := fun e => nd ((congrArg covector e).trans covector_zero)
  obtain ⟨ci,cv,rk⟩ := size_when_both (I := I) (V := V) bal
    ((primal_axis hw nw).mpr lx) ((dual_axis hh nh).mpr ld)
  obtain ⟨sw, tw⟩ := zeros_iff.mp zx
  obtain ⟨sh, th⟩ := support_iff.mp sd
  exact ⟨ci,cv,rk,h,w,sh,sw,th,tw⟩

theorem of_live (t : Live zeta I V) : circuitPoint (address (I,V)) := by
  rcases t with ⟨ci,cv,rk,h,w,sh,sw,th,tw⟩
  have bal : I.card = (freqZeros V).card := by
    have e := reflected_size V
    omega
  have prop : proper (address (I,V)) := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < I.card by rw [ci]; decide)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < V.card by rw [cv]; decide)
    refine ⟨⟨.inl i,hi⟩,⟨.inr (-j),?_⟩⟩
    change -j ∉ freqZeros V
    rw [in_freqZeros,neg_neg,not_not]
    exact hj
  have zx := (zeros_iff (I := I) (V := V) (w := w)).mpr ⟨sw,tw⟩
  have sd := (support_iff (I := I) (V := V) (h := h)).mpr ⟨sh,th⟩
  have hw : w ∈ K zeta I V :=
    common_iff.mp fun m hm => (zx m).mpr hm
  have hh : h ∈ K zeta V I := by
    apply dual_mem_iff.mp
    intro m absent
    by_contra ne
    exact absent ((sd m).mp ne)
  have nw := supported_nonzero cv sw
  have nh := supported_nonzero ci sh
  have nx : F w ≠ 0 := fun e => nw (F_inj (e.trans F_zero.symm))
  obtain ⟨dr,dl⟩ := both_when_size ci cv rk
  exact ⟨prop,bal,⟨F w,nx,zx,(primal_axis hw nw).mp dr⟩,
    ⟨covector h,covector_nonzero nh,sd,is_relation h,(dual_axis hh nh).mp dl⟩⟩

end
end RF.CyclicRootRoles.At22.Literal
