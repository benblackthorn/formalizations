module

public import Order25OrbitAffineFourier

public section

/- Actual choices of origins are allowed to give either branch. The
   product branch lands in the same zero grid, never an extra class. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
open TransposeJoin

/-- The orbit form with offset D, two separate increments and an inner bilinear term of scale l. -/
@[expose]
def mould (D : Surface) (P Q : Lane) (l : Five) : Table :=
  fun i j => D i.1 j.1 + i.2*P j.1 + j.2*Q i.1 + l*i.2*j.2

variable {D : Surface} {P Q : Lane} {l : Five}

theorem zero_maps (h : BothFull (mould D P Q 0)) :
    Function.Surjective P ∧ Function.Surjective Q := by
  have ne : ((0,1) : Site) ≠ (0,0) := by decide
  constructor
  · intro v
    obtain ⟨j,e⟩ := h.1 (0,1) (0,0) ne v
    refine ⟨j.1,?_⟩
    calc
      _ = mould D P Q 0 (0,1) j - mould D P Q 0 (0,0) j := by unfold mould; ring
      _ = v := e
  · intro v
    obtain ⟨i,e⟩ := h.2 (0,1) (0,0) ne v
    refine ⟨i.1,?_⟩
    calc
      _ = mould D P Q 0 i (0,1) - mould D P Q 0 i (0,0) := by unfold mould; ring
      _ = v := e

theorem zero_covered (h : BothFull (mould D P Q 0)) :
    Covered (tag (mould D P Q 0)) := by
  obtain ⟨hp,hq⟩ := zero_maps h
  let p := relabel P hp
  let q := relabel Q hq
  let E : Surface := fun s k => D (q.symm s) (p.symm k)
  have move : Ordinary (plain E) (mould D P Q 0) := by
    refine ⟨⟨liftFirst q,liftFirst p,fun _ => 0,fun _ => 0⟩,?_⟩
    rintro ⟨s,u⟩ ⟨k,x⟩
    change D s k+u*p k+x*q s+0*u*x =
      u*p k+q s*x+D (q.symm (q s)) (p.symm (p k))+0+0
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    ring
  exact (transfer_covered move).mp (plain_covered E)

/-- Scale the inner coordinate by l and add a translation depending on its outer label. -/
def stretch (l : Five) (hl : l≠0) (P : Lane) : Equiv.Perm Site where
  toFun j := (j.1,l*j.2+P j.1)
  invFun j := (j.1,l^3*(j.2-P j.1))
  left_inv j := by
    refine Prod.ext rfl ?_
    change l^3*(l*j.2+P j.1-P j.1) = j.2
    rw [add_sub_cancel_right,← mul_assoc,mul_comm (l^3) l,inv5 _ hl,one_mul]
  right_inv j := by
    refine Prod.ext rfl ?_
    change l*(l^3*(j.2-P j.1))+P j.1=j.2
    rw [← mul_assoc,inv5 _ hl,one_mul,sub_add_cancel]

/-- For nonzero l the residual offset after separation is D(s,k) − Q(s)P(k)/l. -/
def remainder (D : Surface) (P Q : Lane) (l : Five) : Surface :=
  fun s k => D s k - l^3*Q s*P k

theorem complete_product (D : Surface) (P Q : Lane) (hl : l≠0) :
    Ordinary (separated (remainder D P Q l)) (mould D P Q l) := by
  refine ⟨⟨slide (fun s => l^3*Q s),stretch l hl P,fun _ => 0,fun _ => 0⟩,?_⟩
  rintro ⟨s,u⟩ ⟨k,x⟩
  change D s k + u*P k + x*Q s + l*u*x =
    (u+l^3*Q s)*(l*x+P k)+(D s k-l^3*Q s*P k)+0+0
  calc
    _ = D s k + u*P k + l*l^3*(x*Q s) + l*u*x := by rw [inv5 _ hl,one_mul]
    _ = _ := by ring

theorem product_blank (hl : l≠0) (h : BothFull (mould D P Q l)) :
    Ordinary (array blank) (mould D P Q l) := by
  have move := complete_product D P Q hl
  exact TransposeJoin.append (separated_blank _ (full_move (undo move) h).1) move

theorem split_covered (h : BothFull (mould D P Q l)) :
    Covered (tag (mould D P Q l)) := by
  by_cases hl : l=0
  · subst l
    exact zero_covered h
  · exact (covered_at _).mpr ⟨blank,product_blank hl h⟩

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
