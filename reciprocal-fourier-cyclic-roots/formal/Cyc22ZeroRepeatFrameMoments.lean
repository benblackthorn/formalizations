module

public import Cyc22ZeroRepeatPhysicalLeadingWeight
public import Cyc22BandEightConstantWeightedBridge
import Mathlib.Algebra.BigOperators.Fin

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators Classical
open AdjFold.Twelve (opp)
open AdjFold.Twelve.DoubleIndex (fork)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

private theorem frame_minor_card {V : Shore} (w : OppositeFrame V) :
    (keys V (opp w.beta)).card = 3 :=
  Finset.card_eq_three.mpr ⟨w.x,w.y,w.z,w.xy,w.xz,w.yz,w.minor⟩

/-- The positive sector's actual majority orientation is the one in the
existing chosen original opposite frame. Its center and sign are intrinsic. -/
theorem frame_matches_positive_columns {V : Shore}
    (hV : V ∈ ConstantColumns.columns)
    (beta : Fin 2) (hb : (keys V beta).card = 5) :
    let w := originalOppositeFrame hV
    beta = w.beta ∧ (w.eps = 1 ∨ w.eps = -1) ∧
      (∀ x ∈ keys V (opp beta), x ∈ level w.o (-w.eps)) := by
  let w := originalOppositeFrame hV
  have hminor := frame_minor_card w
  have same (b : Fin 2) (hc : (keys V b).card = 5) : b = w.beta := by
    rcases fork b w.beta with e | e
    · exact e
    · rw [e,hminor] at hc
      omega
  obtain ⟨b,o,eps,sign,major,sub,_⟩ := ConstantColumns.mem_columns.mp hV
  have bcard : (keys V b).card = 5 := by rw [major,level_size o sign]
  have bw := same b bcard
  have betaw := same beta hb
  rw [bw,w.major] at major
  have sz : (level w.o w.eps).card = 5 := by rw [major,level_size o sign]
  have s1 := ConstantColumns.centered_sum w.o w.eps
  have s2 := ConstantColumns.centered_sum o eps
  rw [Finset.sum_sub_distrib,Finset.sum_const,sz,nsmul_eq_mul] at s1
  rw [← major,Finset.sum_sub_distrib,Finset.sum_const,sz,nsmul_eq_mul] at s2
  have ow : o = w.o := by
    apply mul_left_cancel₀ (by decide : (5 : K) ≠ 0)
    linear_combination s1-s2
  have epw : eps = w.eps := by
    have nonempty : (level w.o w.eps).Nonempty := Finset.card_pos.mp (by rw [sz]; decide)
    obtain ⟨x,hx⟩ := nonempty
    have a := level_iff.mp hx
    have b := level_iff.mp (major ▸ hx)
    rw [ow] at b
    exact b.symm.trans a
  refine ⟨betaw,?_,?_⟩
  · simpa only [epw] using sign
  · intro x hx
    have h : x ∈ keys V (opp b) := by simpa only [bw,← betaw] using hx
    simpa only [ow,epw] using sub h

/-- An order of the *existing* chosen three physical minority keys. -/
@[expose] noncomputable def OppositeFrame.minorityOrder {V : Shore} (w : OppositeFrame V) :
    Fin 3 ≃ ↥(keys V (opp w.beta)) :=
  Equiv.ofBijective
    (fun j => ⟨(![w.x,w.y,w.z] : Fin 3 → K) j,by
      rw [w.minor]
      fin_cases j <;> simp⟩)
    ⟨by
      intro i j e
      have he := congrArg Subtype.val e
      fin_cases i <;> fin_cases j <;>
        simp_all [w.xy,w.xz,w.yz,w.xy.symm,w.xz.symm,w.yz.symm],
      by
        intro t
        have ht := (congrArg (fun s : Finset K => t.val ∈ s) w.minor).mp t.property
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with ht | ht | ht
        · exact ⟨0,Subtype.ext ht.symm⟩
        · exact ⟨1,Subtype.ext ht.symm⟩
        · exact ⟨2,Subtype.ext ht.symm⟩⟩

theorem OppositeFrame.minorityOrder_read {V : Shore} (w : OppositeFrame V) (i : Fin 3) :
    (w.minorityOrder i).val = (![w.x,w.y,w.z] : Fin 3 → K) i := rfl

theorem shifted_level_product (o eps t : K) (sgn : eps = 1 ∨ eps = -1) :
    keyRootValue (level o eps) t = (t-o)^5-eps := by
  let f : K → K := fun x => o+x
  have inj : Function.Injective f := fun _ _ h => add_left_cancel h
  have img : (level 0 eps).image f = level o eps := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      have e := level_iff.mp hu
      apply level_iff.mpr
      simpa [f] using e
    · intro hx
      refine Finset.mem_image.mpr ⟨x-o,?_,?_⟩
      · exact level_iff.mpr (by simpa using level_iff.mp hx)
      · dsimp [f]; ring
  rw [keyRootValue,← img,Finset.prod_image inj.injOn]
  have eq : (∏ x ∈ level 0 eps, (t-f x)) =
      ∏ x ∈ level 0 eps, ((t-o)-x) := by
    exact Finset.prod_congr rfl fun _ _ => by dsimp [f]; ring
  rw [eq]
  rcases sgn with rfl | rfl
  · exact (by decide : ∀ u : K, (∏ x ∈ level 0 1, (u-x)) = u^5-1) (t-o)
  · exact (by decide : ∀ u : K, (∏ x ∈ level 0 (-1), (u-x)) = u^5-(-1)) (t-o)

/-- Root derivative readback, preserving the order only in the labels
of the two remaining physical keys. -/
theorem three_key_derivative (C N : Finset K) (sep : Disjoint C N)
    (i j l : K) (hi : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hN : N = {i,j,l}) :
    (keyRootPoly N).derivative.eval l = (l-i)*(l-j) := by
  have hl : l ∈ N := by simp [hN]
  rw [(key_derivative_at_omission C N sep l hl).2]
  have e : N.erase l = {i,j} := by
    ext x
    simp only [hN,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨ne,rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (ne rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨hil,Or.inl rfl⟩
      · exact ⟨hjl,Or.inr (Or.inl rfl)⟩
  rw [e,keyRootValue,Finset.prod_insert (by simpa using hi),Finset.prod_singleton]

/-- Unscaled coefficient weights in the original N order x,y,z. -/
@[expose] noncomputable def OppositeFrame.keyWeight {V : Shore} (w : OppositeFrame V) (t : K) : K :=
  keyRootValue (keys V w.beta) t / (keyRootPoly (keys V (opp w.beta))).derivative.eval t

theorem frame_weighted_moment {V : Shore} (hV : V ∈ ConstantColumns.columns)
    (beta : Fin 2) (hb : (keys V beta).card = 5) (sep : Disjoint (keys V beta) (keys V (opp beta)))
    (r : ℕ) :
    let w := originalOppositeFrame hV
    w.keyWeight w.x*(w.x-w.o)^r + w.keyWeight w.y*(w.y-w.o)^r +
      w.keyWeight w.z*(w.z-w.o)^r = w.m r := by
  let w := originalOppositeFrame hV
  obtain ⟨same,sgn,sub⟩ := frame_matches_positive_columns hV beta hb
  rw [same] at sep sub
  let C := keys V w.beta
  let N := keys V (opp w.beta)
  have hx : w.x ∈ N := by unfold N; rw [w.minor]; simp
  have hy : w.y ∈ N := by unfold N; rw [w.minor]; simp
  have hz : w.z ∈ N := by unfold N; rw [w.minor]; simp
  have numerator (t : K) (ht : t ∈ N) : keyRootValue C t = -2*w.eps := by
    unfold C
    rw [w.major,shifted_level_product _ _ _ sgn,level_iff.mp (sub t ht)]
    ring
  have dx : (keyRootPoly N).derivative.eval w.x = (w.x-w.y)*(w.x-w.z) :=
    three_key_derivative C N sep w.y w.z w.x w.yz w.xy.symm w.xz.symm
      (by unfold N; rw [w.minor]; ext t; simp [or_left_comm,or_comm])
  have dy : (keyRootPoly N).derivative.eval w.y = (w.y-w.x)*(w.y-w.z) :=
    three_key_derivative C N sep w.x w.z w.y w.xz w.xy w.yz.symm
      (by unfold N; rw [w.minor]; ext t; simp [or_comm])
  have dz : (keyRootPoly N).derivative.eval w.z = (w.z-w.x)*(w.z-w.y) :=
    three_key_derivative C N sep w.x w.y w.z w.xy w.xz w.yz w.minor
  have divshift (a b : K) : (a-w.o)-(b-w.o) = a-b := by ring
  change keyRootValue C w.x/(keyRootPoly N).derivative.eval w.x*(w.x-w.o)^r +
    keyRootValue C w.y/(keyRootPoly N).derivative.eval w.y*(w.y-w.o)^r +
    keyRootValue C w.z/(keyRootPoly N).derivative.eval w.z*(w.z-w.o)^r = w.m r
  rw [numerator _ hx,numerator _ hy,numerator _ hz,dx,dy,dz]
  simp only [OppositeFrame.m,OppositeFrame.v,moment,divshift,div_eq_mul_inv]
  ring

/-- Any order used by the original positive-sector pair expansion has the
same omitted-key moment as the fixed x,y,z frame. Each term is matched by
its actual omitted label, never by cardinality. -/
theorem frame_weighted_ordered_moment {V : Shore} (hV : V ∈ ConstantColumns.columns)
    (beta : Fin 2) (hb : (keys V beta).card = 5)
    (sep : Disjoint (keys V beta) (keys V (opp beta)))
    (n : Fin 3 ≃ ↥(keys V (opp beta))) (r : ℕ) :
    let w := originalOppositeFrame hV
    (∑ i, w.keyWeight (n i).val * ((n i).val-w.o)^r) = w.m r := by
  let w := originalOppositeFrame hV
  have same := (frame_matches_positive_columns hV beta hb).1
  let g : ↥(keys V (opp w.beta)) → K := fun t => w.keyWeight t.val*(t.val-w.o)^r
  have read : (∑ i, g (w.minorityOrder i)) = w.m r := by
    simp only [g,OppositeFrame.minorityOrder_read,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_succ,add_assoc] using
      frame_weighted_moment hV beta hb sep r
  subst beta
  calc
    _ = ∑ t : ↥(keys V (opp w.beta)), g t := n.sum_comp g
    _ = ∑ i, g (w.minorityOrder i) := (w.minorityOrder.sum_comp g).symm
    _ = _ := read

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
