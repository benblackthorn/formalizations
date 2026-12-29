module

public import Cyc22FixtureMomentRank

public section

/- Width nine, directed first majority eight. All labels stay in
their original shores, with the η=0 and η=1 majority cases both
covered. The receiving owner and the five-majority classification
are not assumed or replaced. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment

variable {K : Type} [Field K] [CharZero K] {q : K} {w : Mask}

theorem original_zero (hq : IsPrimitiveRoot q 22)
    (hw : w.1.card=9) (hk : w.2.card=9)
    (first : labelMajority w.1=8)
    (second : labelMajority w.2=6 ∨ labelMajority w.2=7)
    (cap : labelDoubles w.2 ≤ 1) :
    physical q w = 9 := by
  obtain ⟨b,rm,rs,_⟩ := choose_long w.1
  obtain ⟨e,cm,cs,ct⟩ := choose_long w.2
  have short : (sheet w.1 (!b)).card=1 := by omega
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp short
  have triple : ((sheet w.1 b)ᶜ : Finset F).card=3 := by
    rw [Finset.card_compl,show Fintype.card F=11 by decide]
    omega
  obtain ⟨x,y,z,xy,xz,yz,holes⟩ := Finset.card_eq_three.mp triple
  have sep {u t : F} (ne : u≠t) : u-r ≠ t-r := by
    intro h
    have eq := congrArg (fun j : F => j+r) h
    simp only [sub_add_cancel] at eq
    exact ne eq
  obtain ⟨d,c,hd,window⟩ := choose_window (sheet w.2 e) (sheet w.2 (!e))
    (cs.trans hk) (ct.le.trans cap)
  have count : (pull d c (sheet w.2 (!e))).card=2 ∨
      (pull d c (sheet w.2 (!e))).card=3 := by
    rw [pull_size hd]
    omega
  have prim := root_ok hq hd
  refine Eq.trans (full_of_left ?_) hw
  intro v hv
  have miss (u : F) (hu : u ∈ ({x,y,z} : Finset F)) :
      amplitude q v b r c (u-r)=0 := by
    have outside : place b u ∉ w.1 := by
      rw [← sheet_mem,← Finset.mem_compl,holes]
      exact hu
    rw [amplitude,sub_add_cancel,hv.off _ outside,zero_mul]
  have hx := miss x (by simp)
  have hy := miss y (by simp)
  have hz := miss z (by simp)
  have rel := signed hq hv hr d c e
  have zero : single v b e r=0 ∧ ∀ t, amplitude q v b r c t=0 := by
    rcases window with domain|⟨share,n,away,domain⟩
    · exact no_disjoint prim count domain (sep xy) (sep xz) (sep yz) hx hy hz rel
    · exact no_shared prim away share domain (sep xy) (sep xz) (sep yz) hx hy hz rel
  exact restore_zero hq hv hr zero.1 zero.2

theorem necessary_iff_five {S : Finset Mask} {m d : Stat}
    (hq : IsPrimitiveRoot q 22) (reads : Reads m d)
    (shape : ∀ w, w ∈ S ↔ w.1.card=9 ∧ w.2.card=9) :
    Necessary q m d S ↔
      ∀ w ∈ S, Fits m d w → m w.1=8 → m w.2=5 → physical q w < 9 →
        On w U V ∨ On w OuterAP.X OuterAP.Y ∨ On w Skew.X Skew.Y := by
  constructor
  · intro h u hu fit h8 h5 drop
    exact h u hu fit ⟨h8,by omega,by omega⟩ drop
  · intro five u hu fit front drop
    obtain ⟨hw,hk⟩ := (shape u).mp hu
    obtain ⟨h8,lo,hi⟩ := front
    by_cases h5 : m u.2=5
    · exact five u hu fit h8 h5 drop
    have leftKey := (reads u.1 hw).1.trans (labelMajority_eq u.1).symm
    have rightKey := (reads u.2 hk).1.trans (labelMajority_eq u.2).symm
    have repKey := (reads u.2 hk).2.trans (labelDoubles_eq u.2).symm
    have budget := fit.1
    have full := original_zero (w:=u) hq hw hk
      (by omega) (by omega) (by omega)
    exact (Nat.ne_of_lt drop full).elim

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
