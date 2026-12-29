module

public import Order25OrbitAffineOrbit
public import Order25OrbitOrdinaryForms
import Order25OrbitAffineAverage
import Order25OrbitOrdinaryShift

public section

/- First normalize each axis separately, then evaluate the five
   representatives with their actual offset multiplicities. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.Plain

/-- Count fixed grids for normalized affine maps, with 125 when both translate by one. -/
def score (p b r d : Five) : ℕ :=
  if b=1 then (if d=1 then 125 else rowCount r p b) else rowCount p r d

private theorem band_normal (a t z : Five) :
    bandCount a t (offset t z)=bandCount a t z := by
  by_cases h : t=1 ∧ z≠0
  · rw [offset,ite_eq_left h,bandCount,bandCount,ite_eq_left h,
      ite_eq_left (show t=1 ∧ (1:Five)≠0 from ⟨h.1,by decide⟩)]
  · rw [offset,ite_eq_right h,bandCount,bandCount,ite_eq_right h]
    simp

private theorem normal_row (p r z : Five) :
    rowCount p r (offset r z) = rowCount p r z := by
  simp only [rowCount,band_normal]

theorem all_pairs (p y r z : Five) :
    Fintype.card (Fixed (op p y r z)) = score p (offset p y) r (offset r z) := by
  rw [Fintype.card_congr (normalize p y r z)]
  by_cases hp : p=1 ∧ y≠0
  · by_cases hr : r=1 ∧ z≠0
    · rw [show offset p y=1 by simp [offset,hp],show offset r z=1 by simp [offset,hr],
          hp.1,hr.1,free_count]
      simp [score]
    · rw [show offset r z=0 by simp [offset,hr],
          Fintype.card_congr (exchange p (offset p y) r 0),row_count]
      rw [score,ite_eq_left (show offset p y=1 by simp [offset,hp]),
          ite_eq_right (show (0 : Five)≠1 by decide),normal_row]
  · rw [show offset p y=0 by simp [offset,hp],row_count,score,
        ite_eq_right (show (0 : Five)≠1 by decide),normal_row]

/-- Sum over the twenty affine maps using multiplicities 1, 4, 5, 5 and 5 for their normal forms. -/
def blend (f : Five → Five → ℕ) : ℕ :=
  f 1 0+4*f 1 1+5*f 2 0+5*f 3 0+5*f 4 0

theorem sum20 (f : Five → Five → ℕ) :
    (∑ a : Aff, f a.1.val (offset a.1.val a.2)) = blend f := by
  have add (t : Five) (ht : t≠1) :
      (∑ y : Five, f t (offset t y)) = 5*f t 0 := by
    rw [five]
    simp [offset,ht]; ring
  have one : (∑ y : Five, f 1 (offset 1 y)) = f 1 0+4*f 1 1 := by
    rw [five,show offset 1 0=0 by decide,show offset 1 1=1 by decide,
      show offset 1 2=1 by decide,show offset 1 3=1 by decide,show offset 1 4=1 by decide]
    ring
  rw [Fintype.sum_prod_type,four]
  simp only [u1,u2,u3,u4,one,add 2 (by decide),add 3 (by decide),add 4 (by decide),blend]; ring

/-- Sum the fixed grid counts over the second affine map with the first map prescribed. -/
def subtotal (p y : Five) : ℕ := blend (score p y)

theorem five_rows : blend subtotal = 2214400 := by
  rw [blend,show subtotal 1 0=2033000 by decide,show subtotal 1 1=800 by decide,
      show subtotal 2 0=1520 by decide,show subtotal 3 0=1520 by decide,
      show subtotal 4 0=32600 by decide]

theorem ordinary_average :
    (∑ a : Pair, Fintype.card (Fixed (act a))) = Fintype.card Pair * 5536 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ a : Aff, subtotal a.1.val (offset a.1.val a.2) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      refine Eq.trans ?_ (sum20 (score a.1.val (offset a.1.val a.2)))
      exact Finset.sum_congr rfl (fun b _ => all_pairs a.1.val a.2 b.1.val b.2)
    _ = _ := by rw [sum20,five_rows,Fintype.card_prod,card_aff]

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.Plain
