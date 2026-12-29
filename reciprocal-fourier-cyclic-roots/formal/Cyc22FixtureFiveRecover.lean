module

import Cyc22FixtureOrigins
public import Cyc22FixtureFiveLabels

public section

/- The target is an actual ordered pair of independent affine images.
The shared-key case is NOT included by this inverse: it is killed
by no_shared before any classification membership is inferred. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment

/-- Membership in one of the three prototype orbit families. -/
@[expose]
def Families (w : Mask) : Prop :=
  On w U V ∨ On w OuterAP.X OuterAP.Y ∨ On w Skew.X Skew.Y

theorem recover {w : Mask} {b e : Bool} {r d c : F} {R : Finset F}
    (su : w.1.card=9) (sv : w.2.card=9)
    (short : sheet w.1 (!b)={r}) (miss : Missing w.1 b r R)
    (hd : d≠0)
    (domain : ∀ j, j ∈ pull d c (sheet w.2 e) ∨
        j ∈ pull d c (sheet w.2 (!e)) ↔ Apart j)
    (hit : Allowed (pull d c (sheet w.2 (!e))) R) :
    Families w := by
  rcases hit with ⟨n,h⟩|⟨n,h⟩
  · refine Or.inl ⟨row_motion su rowA.rigid.inj first_row short miss h,
      col_motion sv colA.rigid.inj hd (by decide : (1:F)≠0) domain ?_⟩
    rw [n]
    exact first_col
  · have col : Motion w.2 OuterAP.Y := by
      rcases n with n|n
      · apply col_motion sv colB.rigid.inj hd (by decide : (1:F)≠0) domain
        rw [n]
        exact plus_col
      · apply col_motion sv colB.rigid.inj hd (by decide : (-1:F)≠0) domain
        rw [n]
        exact minus_col
    rcases h with h|h
    · exact Or.inr (Or.inl ⟨row_motion su rowB.rigid.inj outer_row short miss h,col⟩)
    · exact Or.inr (Or.inr ⟨row_motion su rowC.rigid.inj skew_row short miss h,col⟩)

theorem missing_three {u : Shore} {b : Bool} (r : F) {x y z : F}
    (holes : ((sheet u b)ᶜ : Finset F)={x,y,z}) :
    Missing u b r {x-r,y-r,z-r} := by
  intro t
  rw [← Finset.mem_compl,holes]
  simp only [Finset.mem_insert,Finset.mem_singleton,eq_sub_iff_add_eq]

variable {K : Type} [Field K] [CharZero K] {q : K} {w : Mask}

theorem five_force (hq : IsPrimitiveRoot q 22)
    (su : w.1.card=9) (sv : w.2.card=9)
    (first : labelMajority w.1=8) (second : labelMajority w.2=5)
    (cap : labelDoubles w.2 ≤ 1) (drop : physical q w < 9) :
    Families w := by
  obtain ⟨b,rm,rs,_⟩ := choose_long w.1
  obtain ⟨e,cm,cs,ct⟩ := choose_long w.2
  have short : (sheet w.1 (!b)).card=1 := by omega
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp short
  have triple : ((sheet w.1 b)ᶜ : Finset F).card=3 := by
    rw [Finset.card_compl,show Fintype.card F=11 by decide]
    omega
  obtain ⟨x,y,z,xy,xz,yz,holes⟩ := Finset.card_eq_three.mp triple
  have missing := missing_three r holes
  have sep {u t : F} (ne : u≠t) : u-r ≠ t-r := by
    intro h
    have eq := congrArg (fun j : F => j+r) h
    simp only [sub_add_cancel] at eq
    exact ne eq
  obtain ⟨d,c,hd,window⟩ := choose_window (sheet w.2 e) (sheet w.2 (!e))
    (cs.trans sv) (ct.le.trans cap)
  have count : (pull d c (sheet w.2 (!e))).card=4 := by
    rw [pull_size hd]
    omega
  have prim := root_ok hq hd
  by_contra outside
  refine (Nat.ne_of_lt drop) (Eq.trans (full_of_left ?_) su)
  intro v hv
  have miss (t : F) (ht : t ∈ ({x,y,z} : Finset F)) :
      amplitude q v b r c (t-r)=0 := by
    have off : place b t ∉ w.1 := by
      rw [← sheet_mem,← Finset.mem_compl,holes]
      exact ht
    rw [amplitude,sub_add_cancel,hv.off _ off,zero_mul]
  have hx := miss x (by simp)
  have hy := miss y (by simp)
  have hz := miss z (by simp)
  have rel := signed hq hv hr d c e
  have zero : single v b e r=0 ∧ ∀ t, amplitude q v b r c t=0 := by
    rcases window with domain|⟨share,n,away,domain⟩
    · rcases disjoint_or_zero prim count domain (sep xy) (sep xz) (sep yz)
        hx hy hz rel with hit|trivialRel
      · exact (outside (recover su sv hr missing hd domain hit)).elim
      · exact trivialRel
    · exact no_shared prim away share domain (sep xy) (sep xz) (sep yz) hx hy hz rel
  exact restore_zero hq hv hr zero.1 zero.2

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
