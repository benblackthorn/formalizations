module

public import RFT41C14SevenCount

public section

/- Common incidence notation. Each key layer is read on its actual bit; in a tie the canonical
long bit is false. There is no quotient by simultaneous row or column sign changes. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- The odd layer is larger, with ties assigned to the even layer. -/
@[expose] def mark (U : Side) : Bool := if width U false < width U true then true else false
/-- Residues of the larger layer, choosing even in a tie. -/
@[expose] def major (U : Side) := keys U (mark U)
/-- Residues of the smaller layer, choosing odd in a tie. -/
@[expose] def minor (U : Side) := keys U (!(mark U))
/-- Specified maximum and minimum parity-layer sizes. -/
@[expose] def shape (i j : ℕ) (U : Side) := large U=i ∧ small U=j

theorem balancedWidths (U : Side) : large U+small U=U.card ∧ small U ≤ large U := by
  have w := Seven.width_eq U
  unfold large small
  omega

theorem widths_at (U : Side) :
    width U (mark U)=large U ∧ width U (!(mark U))=small U := by
  by_cases b : width U false < width U true
  · rw [mark,ite_eq_left b,large,small,max_eq_right b.le,min_eq_left b.le]
    exact ⟨rfl,rfl⟩
  · have h := le_of_not_gt b
    rw [mark,ite_eq_right b,large,small,max_eq_left h,min_eq_right h]
    exact ⟨rfl,rfl⟩

theorem shape.bits {i j : ℕ} (h : shape i j U) :
    width U (mark U)=i ∧ width U (!(mark U))=j :=
  ⟨(widths_at U).1.trans h.1,(widths_at U).2.trans h.2⟩

theorem shape.sizes {i j : ℕ} (h : shape i j U) :
    (major U).card=i ∧ (minor U).card=j := by
  rw [major,minor,keys_card,keys_card]
  exact h.bits

theorem shape.size {i j : ℕ} (h : shape i j U) : U.card=i+j := by
  rw [← (balancedWidths U).1,h.1,h.2]

/-- Integer contribution depending on two residue subsets. -/
abbrev Fee := Finset I → Finset I → ℤ
/-- Evaluate a contribution on the larger and smaller residue sets. -/
@[expose] def atKeys (U : Side) (f : Fee) := f (major U) (minor U)
/-- Contribution for a mask of the required shape, zero otherwise. -/
@[expose] def charge (i j : ℕ) (f : Fee) (U : Side) :=
  if shape i j U then atKeys U f else 0

/-- Contribution at prescribed layer sizes in a fixed orientation. -/
def orientedFee (i j : ℕ) (f : Fee) (r : Bool) (U : Side) :=
  if width U r=i ∧ width U (!r)=j then f (keys U r) (keys U (!r)) else 0

/-- Total contribution over residue sets with the prescribed cardinalities. -/
@[expose] def keyMass (i j : ℕ) (f : Fee) : ℤ :=
  ∑ X : Finset I, ∑ Y : Finset I, tag (X.card=i ∧ Y.card=j)*f X Y
/-- Residue contribution multiplied by the number of distinct orientations. -/
@[expose] def bill (i j : ℕ) (f : Fee) : ℤ :=
  (if i=j then 1 else 2)*keyMass i j f

theorem oriented_sum (i j : ℕ) (f : Fee) (r : Bool) :
    (∑ U, orientedFee i j f r U)=keyMass i j f := by
  rw [via_sides r,keyMass]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  rw [orientedFee,(width_glue r X Y).1,(width_glue r X Y).2,glue_bit,glue_other]
  unfold tag
  split_ifs <;> simp

theorem two_bits {i j : ℕ} (order : j ≤ i) (f : Fee) (U : Side) :
    charge i j f U = orientedFee i j f false U +
      (if i=j then 0 else orientedFee i j f true U) := by
  have a := widths_at U
  have byMark : charge i j f U=orientedFee i j f (mark U) U := by
    rw [charge,shape,atKeys,major,minor,orientedFee,a.1,a.2]; split_ifs <;> rfl
  rw [byMark]
  by_cases b : width U false < width U true
  · have z : orientedFee i j f false U=0 := by
      unfold orientedFee
      apply ite_eq_right
      change ¬(width U false=i ∧ width U true=j)
      omega
    rw [mark,ite_eq_left b,z,zero_add]
    by_cases eq : i=j
    · rw [ite_eq_left eq]
      unfold orientedFee
      apply ite_eq_right
      change ¬(width U true=i ∧ width U false=j)
      omega
    · rw [ite_eq_right eq]
  · rw [mark,ite_eq_right b]
    by_cases eq : i=j
    · rw [ite_eq_left eq,add_zero]
    · have z : orientedFee i j f true U=0 := by
        unfold orientedFee
        apply ite_eq_right
        change ¬(width U true=i ∧ width U false=j)
        omega
      rw [ite_eq_right eq,z,add_zero]

theorem charge_sum {i j : ℕ} (order : j ≤ i) (f : Fee) :
    (∑ U, charge i j f U)=bill i j f := by
  simp_rw [two_bits order]
  by_cases e : i=j
  · simp only [ite_eq_left e,add_zero,oriented_sum,bill,one_mul]
  · simp only [ite_eq_right e,Finset.sum_add_distrib,oriented_sum,bill,two_mul]

end RF.T41.Fourteen.Rows.SixTally
