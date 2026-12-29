module

public import Cyc22FixtureOrbitRank

public section

/- Invariants on the actual nine labels. No decision over sets of masks. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover

/-- Finite set of sites in the cyclic group of order twenty-two. -/
abbrev Shore := Finset G
/-- Ordered pair of shores used to index a Fourier minor. -/
abbrev Mask := Shore × Shore

/-- Cyclic index underlying a member of a shore. -/
@[expose] def key (w : Shore) (i : ↥w) : G := i.val

/-- Reindexing of a shore by an invertible affine move of the nine labels. -/
@[expose]
def Motion (w : Shore) (X : Nine) : Prop :=
  ∃ (p : ↥w ≃ Fin 9) (a c e : G), e*a = 1 ∧ ∀ i, key w i = a*X (p i)+c

/-- Separate affine representations of the two shores by the two tuples. -/
@[expose]
def On (w : Mask) (X Y : Nine) : Prop := Motion w.1 X ∧ Motion w.2 Y

variable {I : Type} [Fintype I]

/-- Pair of labels with midpoint equal to the mean of the nine sites. -/
def chord (R : I → G) (i j : I) : Prop :=
  9 * (R i + R j) = 2 * (∑ k, R k)

/-- Reflection symmetry of the nine labels about their mean. -/
def mirror (R : I → G) : Prop := ∀ i, ∃ j, chord R i j
/-- Occurrence of a site at the mean of the nine labels. -/
def hit (R : I → G) : Prop := ∃ i, chord R i i

private theorem moved {R : I → G} {X : Nine} (p : I ≃ Fin 9)
    (a c e : G) (unit : e*a = 1) (h : ∀ i, R i = a*X (p i)+c) (i j : I) :
    chord R i j ↔ chord X (p i) (p j) := by
  have sm : (∑ k, R k) = a*(∑ k, X k)+9*c := by
    calc
      _ = ∑ k, (a*X (p k)+c) := Finset.sum_congr rfl (fun k _ => h k)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp p X,
          Finset.sum_const, Finset.card_univ, Fintype.card_congr p, Fintype.card_fin]
        simp [nsmul_eq_mul]
  have diff : 9*(R i+R j)-2*(∑ k, R k) =
      a*(9*(X (p i)+X (p j))-2*(∑ k, X k)) := by
    rw [sm, h i, h j]
    ring
  unfold chord
  constructor
  · intro hR
    have z := diff.symm.trans (sub_eq_zero.mpr hR)
    have t := congrArg (fun x : G => e*x) z
    change e*(a*(9*(X (p i)+X (p j))-2*(∑ k, X k))) = e*0 at t
    rw [← mul_assoc e a, unit, one_mul, mul_zero] at t
    exact sub_eq_zero.mp t
  · intro hX
    apply sub_eq_zero.mp
    rw [diff, hX, sub_self, mul_zero]

theorem Motion.invariants {w : Shore} {X : Nine} (hw : Motion w X) :
    (mirror (key w) ↔ mirror X) ∧ (hit (key w) ↔ hit X) := by
  obtain ⟨p,a,c,e,u,h⟩ := hw
  have t := moved (R := key w) (X := X) p a c e u h
  constructor
  · constructor
    · intro hy i
      obtain ⟨j,hj⟩ := hy (p.symm i)
      refine ⟨p j, ?_⟩
      simpa only [p.apply_symm_apply] using (t _ _).mp hj
    · intro hy i
      obtain ⟨j,hj⟩ := hy (p i)
      refine ⟨p.symm j, (t _ _).mpr ?_⟩
      simpa only [p.apply_symm_apply] using hj
  · constructor
    · rintro ⟨i,hi⟩
      exact ⟨p i,(t _ _).mp hi⟩
    · rintro ⟨i,hi⟩
      refine ⟨p.symm i,(t _ _).mpr ?_⟩
      simpa only [p.apply_symm_apply] using hi

/- Actual column sums are 88 and 110; both row sums below are 87.
At B and C the literal column 13 (index 3) has no reflected mate.
At B the literal row 6 (index 2) hits its own chord. -/
private theorem a_mirror : mirror V := by
  have t : (∑ i, V i) = 0 := by decide
  unfold mirror chord
  rw [t]
  decide

private theorem b_asym : ¬ mirror OuterAP.Y := by
  have t : (∑ i, OuterAP.Y i) = 0 := by decide
  intro h
  have bad := h 3
  unfold chord at bad
  rw [t] at bad
  exact (by decide : ¬ ∃ j, 9*(OuterAP.Y 3 + OuterAP.Y j) = 2*0) bad

private theorem b_hit : hit OuterAP.X := by
  refine ⟨2, ?_⟩
  unfold chord
  decide

private theorem c_miss : ¬ hit Skew.X := by
  have t : (∑ i, Skew.X i) = 21 := by decide
  unfold hit chord
  rw [t]
  decide

theorem separateA {w : Mask} {X : Nine}
    (ha : On w U V) (hb : On w X OuterAP.Y) : False :=
  b_asym (hb.2.invariants.1.mp (ha.2.invariants.1.mpr a_mirror))

theorem separateBC {w : Mask} (hb : On w OuterAP.X OuterAP.Y)
    (hc : On w Skew.X Skew.Y) : False :=
  c_miss (hc.1.invariants.2.mp (hb.1.invariants.2.mpr b_hit))

variable {K : Type} [Field K]

/-- Rank of the Fourier matrix restricted to the given shore pair. -/
@[expose] def physical (q : K) (w : Mask) : ℕ := (table q (key w.1) (key w.2)).rank

theorem On.rank [CharZero K]
    {q : K} (hq : IsPrimitiveRoot q 22) {X Y : Nine} (kind : Prototype X Y)
    {w : Mask} (hw : On w X Y) : physical q w = 8 := by
  rcases hw with ⟨⟨p,a,c,e,ea,hr⟩,⟨s,b,d,f,fb,hs⟩⟩
  have unit : a*b*(e*f) = 1 := by
    calc
      _ = e*a*(f*b) := by ring
      _ = _ := by rw [ea,fb,one_mul]
  exact rank_at_orbit hq kind (key w.1) (key w.2) p s a b c d (e*f) unit hr hs

end Cyc22.Eleven.Fixture.Transport.Cover
end
