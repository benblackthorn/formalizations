module

public import RFT41C14BoundaryActual

public section

/- Produce the simultaneous trap from the original two-sided witness;
   the last transposition is of physical shores, not of frequencies. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

variable {M N Y Z : Layer} {w v l s : Slice}

theorem Wire.tied (h : Wire q M N Y Z w v l s) (hq : IsPrimitiveRoot q 14)
    (ms : M.card = 5) (ns : N.card = 2) (zs : Z.card = 3)
    (meet : (Y ∩ Z).card = 1) (omitted : ((Y ∪ Z)ᶜ).card = 1) : False := by
  obtain ⟨e,d,y,z,sc⟩ := normalize Y Z meet omitted zs
  obtain ⟨u,r,ur,P⟩ := two_keys Mᶜ (by rw [Finset.card_compl,ZMod.card,ms])
  obtain ⟨i,j,ij,N₂⟩ := two_keys N ns
  obtain ⟨p,a,ha,pu,pr⟩ := make_pair d u r sc.nz ur
  obtain ⟨n,b,hb,nj,ni⟩ := make_pair d j i sc.nz ij.symm
  have pair := h.moved_signs sc
  have bad : Trap q p a n b y z (onGrid e d (l+s)) (onGrid e d (l-s))
      (onGrid e d (image q w)) (onGrid e d (image q v)) := by
    refine ⟨ha,hb,sc.y0,sc.y1,sc.z0,sc.z1,sc.yz,?_,?_,
      h.moved_right hq sc ur P pu pr,h.moved_left hq sc ij N₂ ni nj,
      ?_,?_,?_,pair.1,pair.2⟩
    · rw [onGrid,onGrid,Pi.add_apply,Pi.sub_apply]
      rw [show ∀ x y : ℂ, x+y+(x-y)=2*x by intros; ring]
      exact mul_ne_zero (by norm_num) ((h.front _).mpr sc.start.1)
    · exact fun zero => sc.stop.2 ((h.minus _).mpr zero)
    · rw [ni]
      exact h.moved_row hq sc i (by rw [N₂]; simp)
    · rw [nj]
      exact h.moved_row hq sc j (by rw [N₂]; simp)
    · rw [pr]
      exact h.moved_col hq sc r (Finset.mem_compl.mp (by rw [P]; simp))
  exact bad.impossible hq

variable {U V : Mask} {d x : Axis}

theorem Frame.oriented (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14)
    (lt : few U < few V) : False := by
  obtain ⟨ns,ms,zs,_,_⟩ := h.two hq lt
  have meet := h.repeated hq lt
  refine (h.toLive.wire hq (major U) (major V)).tied hq ms ns zs ?_ ?_
  · rw [bit_meet]; exact meet
  · rw [bit_join,Finset.card_compl,ZMod.card]
    have n := keys_count V
    have s := h.midpoint hq
    omega

theorem Frame.impossible (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14) : False := by
  rcases lt_or_gt_of_ne (h.unequal hq) with e|e
  · exact h.oriented hq e
  · exact h.flip.oriented hq e

theorem no_support (hq : IsPrimitiveRoot q 14) : NoSupport q := by
  apply by_small
  intro U V hit total small d x live
  have other : V.Nonempty := Finset.card_pos.mp (by omega)
  exact (show Frame q U V d x from ⟨live,hit,other,total⟩).impossible hq

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
