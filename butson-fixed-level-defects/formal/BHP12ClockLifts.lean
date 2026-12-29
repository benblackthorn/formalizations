module

public import BHP12ClockDifference

public section

namespace Butson.DirectionLaw.Exceptional.Words
open Butson.DirectionLaw.Exceptional.Isolation

/-- Apply a word in the original coordinates where block one is exceptional. -/
@[expose] def oldRun : List Letter → Slot → Slot
  | [] => id
  | w :: ws => fun x => Clock.act colour w.val (oldRun ws x)

theorem to_original (xs : List Letter) (x : Slot) :
    oldRun xs (Clock.oldSlot x) = Clock.oldSlot (run xs x) := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    change Clock.act colour w.val (oldRun ws (Clock.oldSlot x)) =
      Clock.oldSlot (Clock.act Clock.pi0 w.val (run ws x))
    rw [ih, Clock.move]

/- The right-hand T shifts the source j to j-1. Consequently T⁻¹ X T
   moves each marked location one unit forwards. -/
/-- Conjugate by the unit step to shift every marked site forward by one. -/
def push (x : Box) : Box := cross 1 tRev (cross 1 x tBox)

theorem push_word {x : Box} (h : K x) : K (push x) := by
  have t := join (s := 0) (x := x) h wordT
  rw [show (1 : F) + 0 = 1 by decide] at t
  have u := join wordR t
  rw [show (1 : F) + 4 = 0 by decide] at u
  exact u

private theorem push_fst (x : Box) (i d : F) :
    (push x i).1 d = (tBox i).1 ((x (i-1)).1 ((tBox i).1 d)) := by
  have back : ∀ j a : F, (tRev (j-1)).1 a = (tBox j).1 a := by decide
  exact back i ((x (i-1)).1 ((tBox i).1 d))

theorem push_inverse {x xr : Box} (h : mul x xr = one) :
    mul (push x) (push xr) = one := by
  have sq : ∀ i d : F, (tBox i).1 ((tBox i).1 d) = d := by decide
  apply box_ext
  intro i d
  constructor
  · have e (b : F) : (x (i-1)).1 ((xr (i-1)).1 b) = b :=
      congrArg (fun z : Box => (z (i-1)).1 b) h
    change (push x i).1 ((push xr i).1 d) = d
    rw [push_fst x, push_fst xr, sq, e, sq]
  · exact congrArg (fun z : Box => (z (i-1)).2 d) h

private theorem quietT : Tagged tBox (fun _ => zeroQ) := by
  constructor
  · unfold carry
    decide
  · decide

private theorem quietR : Tagged tRev (fun _ => zeroQ) := by
  constructor
  · unfold carry
    decide
  · decide

private theorem neutral (q : Q) : plus zeroQ (plus q zeroQ) = q := by
  have a : ∀ c : Phase, 0+(c+0) = c := by decide
  have b : ∀ c : Bit, 0+(c+0) = c := by decide
  obtain ⟨v,w⟩ := q
  simp only [plus, zeroQ, a, b]

theorem push_tag {x : Box} {i j : F} (h : Tagged x (delta i j)) :
    Tagged (push x) (delta (i+1) (j+1)) := by
  have e : ∀ a b : F, a-1 = b ↔ a = b+1 := by decide
  have eq : (fun b => plus zeroQ (plus (delta i j (b-1)) zeroQ)) =
      delta (i+1) (j+1) := by
    funext b
    rw [neutral]
    simp only [delta, e]
  rw [← eq]
  exact tagged_cross 1 quietR (tagged_cross 1 h quietT)

/-- A zero-displacement word and its inverse realize a two-site difference of tags. -/
@[expose] def Difference (i j : F) : Prop :=
  ∃ x xr, K x ∧ K xr ∧ mul x xr = one ∧ mul xr x = one ∧ Tagged x (delta i j)

theorem seed_edge : Difference 0 3 :=
  ⟨base,undoBase,acts.1,acts.2,base_inverse.1,base_inverse.2,base_tag⟩

theorem translate {i j : F} (h : Difference i j) : Difference (i+1) (j+1) := by
  obtain ⟨x,xr,hx,hr,r,l,m⟩ := h
  exact ⟨push x,push xr,push_word hx,push_word hr,push_inverse r,push_inverse l,push_tag m⟩

private theorem reverse_order {x xr y yr : Box} (hx : mul x xr = one)
    (hy : mul y yr = one) : mul (mul x y) (mul yr xr) = one := by
  change mul x (mul (mul y yr) xr) = one
  rw [hy]
  exact hx

theorem path {i j k : F} (u : Difference i j) (v : Difference j k) :
    Difference i k := by
  obtain ⟨x,xr,hx,hr,r,l,m⟩ := u
  obtain ⟨y,yr,hy,hs,s,t,n⟩ := v
  have tags := tagged_mul m n
  have e : (fun b => plus (delta i j b) (delta j k b)) = delta i k :=
    funext (telescopes i j k)
  rw [e] at tags
  exact ⟨mul x y,mul yr xr,closed hx hy,closed hs hr,reverse_order r s,
    reverse_order t l,tags⟩

theorem adjacent (i : F) : Difference i (i+3) := by
  have a := seed_edge
  have b := translate a
  have c := translate b
  have d := translate c
  have e := translate d
  have cases5 : ∀ j : F, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e

theorem all_differences (i j : F) : Difference i j := by
  have a := adjacent i
  have b := path a (adjacent _)
  have c := path b (adjacent _)
  have d := path c (adjacent _)
  have e := path d (adjacent _)
  have cover : ∀ u v : F, v = u+3 ∨ v = u+3+3 ∨ v = u+3+3+3 ∨
      v = u+3+3+3+3 ∨ v = u+3+3+3+3+3 := by decide
  rcases cover i j with rfl | rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e

theorem actual_lift (i j : F) (ne : i ≠ j) : Lift K i j := by
  obtain ⟨x,xr,hx,hr,ri,_,tag⟩ := all_differences i j
  have e : (fun b => (delta i j b).1) = edge i j := by
    funext b
    by_cases s : b = i
    · have t : b ≠ j := fun u => ne (s.symm.trans u)
      simp only [delta, edge, ite_eq_left s, ite_eq_right t]; rfl
    by_cases t : b = j
    · simp only [delta, edge, ite_eq_right s, ite_eq_left t]; rfl
    · simp only [delta, edge, ite_eq_right s, ite_eq_right t]; rfl
  obtain ⟨p,_⟩ := tag
  rw [e] at p
  exact ⟨x,xr,hx,hr,ri,p⟩

theorem actual_isolation (i : F) : ∀ v : Fin 4, K (load (atSlot i v)) := by
  have n : ∀ b : F, b ≠ b+3 ∧ b ≠ b-3 := by decide
  exact each_slot closed return_five
    (fun j => ⟨actual_lift j _ (n j).1, actual_lift j _ (n j).2⟩) i

end Butson.DirectionLaw.Exceptional.Words
