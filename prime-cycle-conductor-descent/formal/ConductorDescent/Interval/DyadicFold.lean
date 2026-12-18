module

public import ConductorDescent.Interval.DyadicSplit

/-!
# Orienting the four fibres

The two halves and the two fibres within either half may be
exchanged. For a lag interchanging the halves it suffices to
retain two possible orientations of the second pair of fibres.
-/

public section

namespace ConductorDescent.Interval.Dyadic

/-- Merge the two fibres over each point of the two-element quotient. -/
@[expose]
def coarse (x : Quad) : Pair :=
  (x.1.1.plus x.1.2,x.2.1.plus x.2.2)

/-- Each fibre has four sites. The two halves together account
for one complete row of the given inventory. -/
structure Chart (x : Quad) (p : ℕ × ℕ × ℕ) : Prop where
  one : (∑ i, x.1.1.get i) = 4
  two : (∑ i, x.1.2.get i) = 4
  three : (∑ i, x.2.1.get i) = 4
  four : (∑ i, x.2.2.get i) = 4
  total : (coarse x).1.plus (coarse x).2 = Row.inventory p.1 p.2.1 p.2.2

/-- The quotient tests on a pair of rows in the original order. -/
structure Tests (x y : Quad) (cyclic : Bool) : Prop where
  half : (within (coarse x)).fits (within (coarse y)) 4 = true
  fibre : (internal x).fits (internal y) 1 = true
  room : ((internal x).plus (internal y)).room ((limit x).plus (limit y)) = true
  cross : (across x cyclic false).fits (across y cyclic false) 3 = true

/-- The data required after changing the order of the fibres. -/
private structure Kept (x y : Quad) : Prop where
  half : within (coarse y) = within (coarse x)
  fibre : internal y = internal x
  cap : limit y = limit x
  cross : ∀ p u, ∃ v, across y p v = across x p u

private theorem same (x : Quad) : Kept x x := ⟨rfl,rfl,rfl,fun _ u => ⟨u,rfl⟩⟩

private theorem Kept.trans {x y z : Quad} (a : Kept x y) (b : Kept y z) : Kept x z := by
  refine ⟨b.half.trans a.half,b.fibre.trans a.fibre,b.cap.trans a.cap,fun p u => ?_⟩
  obtain ⟨v,hv⟩ := a.cross p u
  obtain ⟨w,hw⟩ := b.cross p v
  exact ⟨w,hw.trans hv⟩

private theorem exchange (a b : Pair) : Kept (a,b) (b,a) := by
  refine ⟨?_,?_,?_,fun p u => ⟨Bool.xor p u,?_⟩⟩
  · simp [coarse,within,Score.plus,add_comm]
  · simp [internal,Score.plus,add_comm]
  · simp [limit,Score.plus,add_comm]
  cases p <;> cases u <;>
    simp [across,Score.plus,add_comm,add_left_comm,add_assoc]

private theorem left (a b : Pair) : Kept (a,b) (a.swap,b) := by
  refine ⟨?_,?_,?_,fun p u => ⟨!u,?_⟩⟩
  · simp [coarse,Row.plus_comm]
  · simp [internal,within,Score.plus,add_comm]
  · simp [limit,Score.plus,add_comm]
  cases p <;> cases u <;>
    simp [across,Score.plus,add_comm,add_left_comm,add_assoc]

private theorem right (a b : Pair) : Kept (a,b) (a,b.swap) :=
  (exchange a b).trans ((left b a).trans (exchange b.swap a))

private theorem quarters {a b : Pair}
    (x : (∑ i, a.1.get i) = 4) (y : (∑ i, a.2.get i) = 4)
    (z : (∑ i, b.1.get i) = 4) (w : (∑ i, b.2.get i) = 4) :
    ∃ q ∈ refineRow (coarse (a,b)), Kept (a,b) q := by
  have add {c d} (hc : c ∈ (a.1.plus a.2).split 4) (hd : d ∈ (b.1.plus b.2).split 4) :
      (c,d) ∈ refineRow (coarse (a,b)) := List.mem_flatMap.mpr
    ⟨c,hc,List.mem_map.mpr ⟨d,hd,rfl⟩⟩
  rcases Row.either a.1 a.2 x y with r | r <;> rcases Row.either b.1 b.2 z w with s | s
  · exact ⟨_,add r s,same _⟩
  · exact ⟨_,add r s,right _ _⟩
  · exact ⟨_,add r s,left _ _⟩
  · exact ⟨_,add r s,(left a b).trans (right a.swap b)⟩

private theorem arrange {x : Quad} {p : ℕ × ℕ × ℕ} (a : Chart x p) :
    ∃ m ∈ halves p.1 p.2.1 p.2.2, ∃ q ∈ refineRow m,
      Kept x q ∧ within m = within (coarse x) := by
  have first : (∑ i, (coarse x).1.get i) = 8 := by
    simp only [coarse,Row.get_plus,Finset.sum_add_distrib,a.one,a.two]
  have second : (∑ i, (coarse x).2.get i) = 8 := by
    simp only [coarse,Row.get_plus,Finset.sum_add_distrib,a.three,a.four]
  rw [halves,← a.total]
  rcases Row.either _ _ first second with h | h
  · obtain ⟨q,u,v⟩ := quarters a.one a.two a.three a.four
    exact ⟨_,h,q,u,v,rfl⟩
  obtain ⟨q,u,v⟩ := quarters (a := x.2) (b := x.1) a.three a.four a.one a.two
  have r := exchange x.1 x.2
  exact ⟨_,h,q,u,r.trans v,r.half⟩

private theorem listed {i j k : ℕ} (a : i ≤ j) (b : j ≤ k) (c : k < 7) :
    ∃ band ∈ bands, ∀ y ∈ halves i j k, y ∈ others band := by
  have f : ∀ j k : Fin 7, j ≤ k → ∃ band ∈ bands, (j.val,k.val) ∈ band := by
    decide +kernel
  obtain ⟨band,hb,h⟩ := f ⟨j,by omega⟩ ⟨k,c⟩ b
  refine ⟨band,hb,fun y hy => List.mem_flatMap.mpr ⟨(j,k),h,?_⟩⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by dsimp; omega),hy⟩

theorem Done.exclude {x y : Quad} {p : ℕ × ℕ × ℕ} {i j k : ℕ} {c : Bool}
    (ok : Done p) (a : Chart x p) (b : Chart y (i,j,k))
    (h : i ≤ j) (g : j ≤ k) (v : k < 7) (e : Tests x y c) : False := by
  obtain ⟨m,hm,r,hr,ar,rm⟩ := arrange a
  obtain ⟨n,hn,s,hs,bs,sn⟩ := arrange b
  obtain ⟨band,hb,mem⟩ := listed h g v
  have test := ok band hb
  simp only [checked,List.all_eq_true] at test
  have row := test m hm n (mem n hn)
  simp only [reject,rm,sn,e.half,Bool.not_true,Bool.false_or,List.all_eq_true] at row
  have check := row r hr s hs
  simp only [impossible,ar.fibre,bs.fibre,e.fibre,ar.cap,bs.cap,e.room,Bool.not_true,
    Bool.false_or,List.all_eq_true] at check
  obtain ⟨u,hu⟩ := ar.cross c false
  obtain ⟨w,hw⟩ := bs.cross c false
  have both (d : Bool) : d ∈ [false,true] := by cases d <;> simp
  have fail := check c (both _) u (both _) w (both _)
  simp [hu,hw,e.cross] at fail

end ConductorDescent.Interval.Dyadic
