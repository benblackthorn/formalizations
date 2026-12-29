module

public import BHP12ClockLifts

public section

/- Exact quotient support on the synchronized clock projection only. -/
namespace Butson.DirectionLaw.Exceptional.Words
open Butson.DirectionLaw.Exceptional.Isolation

/-- Sum the five local tags in the product of the ternary and binary groups. -/
@[expose] def sum5 (p : F → Q) : Q :=
  plus (p 0) (plus (p 1) (plus (p 2) (plus (p 3) (p 4))))

/-- A tag assignment is realized by a word with zero total displacement. -/
@[expose] def Visible (q : F → Q) : Prop := ∃ x, K x ∧ Tagged x q

private theorem assoc (a b c : Q) : plus (plus a b) c = plus a (plus b c) := by
  have p : ∀ x y z : Phase, x+y+z = x+(y+z) := by decide
  have q : ∀ x y z : Bit, x+y+z = x+(y+z) := by decide
  simp only [plus, p, q]

private theorem comm (a b : Q) : plus a b = plus b a := by
  have p : ∀ x y : Phase, x+y = y+x := by decide
  have q : ∀ x y : Bit, x+y = y+x := by decide
  exact Prod.ext (p _ _) (q _ _)

private theorem swap (a b c d : Q) :
    plus (plus a b) (plus c d) = plus (plus a c) (plus b d) := by
  rw [assoc, ← assoc b c d, comm b c, assoc c b d, assoc a c]

private theorem add5 (p q : F → Q) :
    sum5 (fun i => plus (p i) (q i)) = plus (sum5 p) (sum5 q) := by
  unfold sum5
  rw [swap (p 3) (q 3), swap (p 2) (q 2), swap (p 1) (q 1), swap (p 0) (q 0)]

/-- Translate the argument of the five-site profile one step backwards. -/
private def stepBack (p : F → Q) : F → Q := fun i => p (i-1)

private theorem shift1 (p : F → Q) : sum5 (stepBack p) = sum5 p := by
  change plus (p 4) (plus (p 0) (plus (p 1) (plus (p 2) (p 3)))) = sum5 p
  rw [comm (p 4)]
  simp only [assoc, sum5]

private theorem shift5 (p : F → Q) (s : F) : sum5 (fun i => p (i-s)) = sum5 p := by
  have five : ∀ i : F, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have a := shift1 p
  have b := (shift1 (stepBack p)).trans a
  have c := (shift1 (stepBack (stepBack p))).trans b
  rcases five s with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact a
  · exact b
  · exact c
  · exact (shift1 (stepBack (stepBack (stepBack p)))).trans c

/- The nonzero unit parameter is w, not u. Each carrier row below has
   at most 5 slots × 4 Klein values × 5 slope inputs. -/
/-- Elementary tag profile contributed by a single letter of the clock action. -/
private def marks (w : F) : F → Q :=
  if w = 2 ∨ w = 3 then delta w 0 else fun _ => zeroQ

private theorem atom_tag (w : F) (hw : w ≠ 0) :
    Tagged (frame w) (marks w) ∧ sum5 (marks w) = zeroQ := by
  have four : ∀ i : F, i ≠ 0 → i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  let pkt := fun i : F =>
    if i = 1 then tBox else if i = 2 then uBox else if i = 3 then uRev else tRev
  have recode : frame w = pkt w := by
    unfold pkt
    rcases four w hw with rfl | rfl | rfl | rfl <;> apply box_ext <;> decide
  rw [recode]
  unfold pkt
  rcases four w hw with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨⟨?_,?_⟩,?_⟩
    · unfold carry
      decide
    · decide
    · decide

/-- The word realizes the specified displacement and local actions on both moving branches. -/
private def Draw (xs : List Letter) (t : F) (x : Box) : Prop :=
  ∀ j h d : F, h ≠ 0 →
    run xs (Clock.place 2 j h d) = Clock.place 2 (j-t) h ((x j).1 d) ∧
    run xs (Clock.place 3 j h d) = Clock.place 3 (j-t) h ((x j).2 d)

private theorem profiles (xs : List Letter) :
    ∃ t x p, Draw xs t x ∧ Tagged x p ∧ sum5 p = zeroQ ∧
      ∀ i d : F, d ≠ 0 → (x i).1 d ≠ 0 := by
  induction xs with
  | nil =>
    refine ⟨0,one,(fun _ => zeroQ),?_,⟨?_,?_⟩,?_,?_⟩
    · intro j h d _
      have z : ∀ i : F, i-0 = i := by decide
      rw [z]
      exact ⟨rfl,rfl⟩
    · intro i v d
      rfl
    · intro i d
      rfl
    · rfl
    · exact fun _ _ hd => hd
  | cons w xs ih =>
    obtain ⟨t,x,p,draw,tag,total,safe⟩ := ih
    obtain ⟨letterTag,letterSum⟩ := atom_tag w.val w.property
    refine ⟨t+w.val,cross t (frame w.val) x,(fun i => plus (marks w.val (i-t)) (p i)),
      ?_, tagged_cross t letterTag tag, ?_, ?_⟩
    · intro j h d hh
      have minus : ∀ i u v : F, i-u-v = i-(u+v) := by decide
      constructor
      · simp only [run, (draw j h d hh).1, single _ _ _ _ _ w.property hh, minus]; rfl
      · simp only [run, (draw j h d hh).2, single _ _ _ _ _ w.property hh, minus]; rfl
    · rw [add5 (fun i => marks w.val (i-t)) p, shift5, letterSum, total]; rfl
    · intro i d hd
      have nx := safe i d hd
      have k := Clock.four_slopes 2 w.val ((x i).1 d) w.property nx
      change face 2 w.val (i-t) ((x i).1 d) ≠ 0
      unfold face
      split
      · exact k.2
      split
      · exact k.1
      · exact nx

private theorem recover (a j k u v : F)
    (e : Clock.place a j 1 u = Clock.place a k 1 v) : u = v := by
  have unit : ∀ b : F, b*1 = b := by decide
  have ij : j*1 = k*1 := congrArg (fun z : Slot => z.2.1) e
  rw [unit, unit] at ij
  subst k
  have p : (if j = 0 then Clock.C a 1 u else u) =
      (if j = 0 then Clock.C a 1 v else v) := congrArg (fun z : Slot => z.2.2.2) e
  by_cases h : j = 0
  · rw [ite_eq_left h, ite_eq_left h] at p
    have b := congrArg (Clock.Ci a 1) p
    rw [(Clock.slopes a 1 u (by decide)).2, (Clock.slopes a 1 v (by decide)).2] at b
    exact b
  · simpa only [ite_eq_right h] using p

theorem profile {s : F} {x : Box} (hw : Word s x) :
    ∃ p, Tagged x p ∧ sum5 p = zeroQ ∧ ∀ q, Tagged x q → q = p := by
  obtain ⟨xs,physical⟩ := hw
  obtain ⟨t,y,p,draw,hp,hz,safe⟩ := profiles xs
  have equal : x = y := by
    apply box_ext
    intro i d
    have a := physical i 1 d (by decide)
    have b := draw i 1 d (by decide)
    exact ⟨recover _ _ _ _ _ (a.1.symm.trans b.1), recover _ _ _ _ _ (a.2.symm.trans b.2)⟩
  subst y
  refine ⟨p,hp,hz,?_⟩
  intro q hq
  obtain ⟨cp,bp⟩ := hp
  obtain ⟨cq,bq⟩ := hq
  funext i
  apply Prod.ext
  · have distinguishing : ∀ v : F, v ≠ 0 → ∀ u w : Phase,
        ray (turn u 1) v = ray (turn w 1) v → u = w := by decide
    exact distinguishing _ (safe i 1 (by decide)) _ _ ((cq i 1 1).symm.trans (cp i 1 1))
  · have distinguishing : ∀ u w : Bit, parity u 1 = parity w 1 → u = w := by decide
    exact distinguishing _ _ ((bq i 1).symm.trans (bp i 1))

theorem upper {q : F → Q} (h : Visible q) : sum5 q = zeroQ := by
  obtain ⟨x,hx,tag⟩ := h
  obtain ⟨p,_,h0,uniq⟩ := profile (s := 0) (x := x) hx
  rw [uniq q tag]
  exact h0

theorem visible_add {p q : F → Q} (hp : Visible p) (hq : Visible q) :
    Visible (fun i => plus (p i) (q i)) := by
  obtain ⟨x,hx,m⟩ := hp
  obtain ⟨y,hy,n⟩ := hq
  exact ⟨mul x y, closed hx hy, tagged_mul m n⟩

/-- A realizable profile has the prescribed single impulse away from the balancing site four. -/
private def Spike (i : F) (v : Q) : Prop :=
  ∃ q, Visible q ∧ ∀ b : F, b ≠ 4 → q b = if b = i then v else zeroQ

private theorem spike_add {i : F} {v w : Q} (hv : Spike i v) (hw : Spike i w) :
    Spike i (plus v w) := by
  obtain ⟨p,hp,a⟩ := hv
  obtain ⟨q,hq,b⟩ := hw
  refine ⟨_,visible_add hp hq,?_⟩
  intro j hj
  rw [a j hj, b j hj]
  by_cases e : j = i
  · simp only [ite_eq_left e]
  · simp only [ite_eq_right e]; rfl

private theorem spike (i : F) (v : Q) : Spike i v := by
  obtain ⟨x,_,hx,_,_,_,t⟩ := all_differences i 4
  have a : Spike i (1,1) := by
    refine ⟨delta i 4,⟨x,hx,t⟩,?_⟩
    intro b h
    by_cases e : b = i
    · simp only [delta, ite_eq_left e, ite_eq_right h]; rfl
    · simp only [delta, ite_eq_right e, ite_eq_right h]; rfl
  have b := spike_add a a
  have c := spike_add b a
  have d := spike_add c a
  have e := spike_add d a
  have f := spike_add e a
  have six : ∀ x : Phase, ∀ y : Bit, ((x,y) : Q) = (1,1) ∨ (x,y) = (2,0) ∨
      (x,y) = (0,1) ∨ (x,y) = (1,0) ∨ (x,y) = (2,1) ∨ (x,y) = (0,0) := by decide
  have cover : ∀ z : Q, z = (1,1) ∨ z = (2,0) ∨ z = (0,1) ∨
      z = (1,0) ∨ z = (2,1) ∨ z = (0,0) := fun ⟨x,y⟩ => six x y
  rcases cover v with rfl | rfl | rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f

private theorem cancel {x y z : Q} (h : plus x y = plus x z) : y = z := by
  have p : ∀ a b c : Phase, a+b = a+c → b = c := by decide
  have q : ∀ a b c : Bit, a+b = a+c → b = c := by decide
  exact Prod.ext (p x.1 _ _ (congrArg Prod.fst h)) (q x.2 _ _ (congrArg Prod.snd h))

theorem exact_sum (q : F → Q) : Visible q ↔ sum5 q = zeroQ := by
  refine ⟨upper,?_⟩
  intro hz
  obtain ⟨a,ha,pa⟩ := spike 0 (q 0)
  obtain ⟨b,hb,pb⟩ := spike 1 (q 1)
  obtain ⟨c,hc,pc⟩ := spike 2 (q 2)
  obtain ⟨d,hd,pd⟩ := spike 3 (q 3)
  let r := fun i => plus (a i) (plus (b i) (plus (c i) (d i)))
  have hr : Visible r := visible_add ha (visible_add hb (visible_add hc hd))
  have front (i : F) (hi : i ≠ 4) : r i = q i := by
    have zl (z : Q) : plus zeroQ z = z := by
      have u : ∀ x : Phase, 0+x = x := by decide
      have v : ∀ x : Bit, 0+x = x := by decide
      exact Prod.ext (u _) (v _)
    have zr (z : Q) : plus z zeroQ = z := (comm z zeroQ).trans (zl z)
    have four : ∀ j : F, j ≠ 4 → j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
    unfold r
    rw [pa i hi, pb i hi, pc i hi, pd i hi]
    rcases four i hi with rfl | rfl | rfl | rfl
    · change plus (q 0) (plus zeroQ (plus zeroQ zeroQ)) = q 0
      simp only [zl, zr]
    · change plus zeroQ (plus (q 1) (plus zeroQ zeroQ)) = q 1
      simp only [zl, zr]
    · change plus zeroQ (plus zeroQ (plus (q 2) zeroQ)) = q 2
      simp only [zl, zr]
    · change plus zeroQ (plus zeroQ (plus zeroQ (q 3))) = q 3
      simp only [zl]
  have last : r 4 = q 4 := by
    have h := (upper hr).trans hz.symm
    unfold sum5 at h
    rw [front 0 (by decide), front 1 (by decide), front 2 (by decide), front 3 (by decide)] at h
    exact cancel (cancel (cancel (cancel h)))
  have eq : r = q := by
    funext i
    by_cases e : i = 4
    · subst i; exact last
    · exact front i e
  rw [← eq]
  exact hr

end Butson.DirectionLaw.Exceptional.Words
