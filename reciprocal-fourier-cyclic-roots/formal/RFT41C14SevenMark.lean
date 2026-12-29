module

public import RFT41C14SevenPulse

public section

/- The two remaining row keys are normalized by the signed difference e−h of common and omitted
keys. No ordering of the omitted and short column dyads is required. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five

variable {ψ : ℂ} {X Y : Finset I} {h e i j a b y z u v : I}

/-- Mixed signed difference over the four choices of signs. -/
@[expose] def quad {R : Type} [CommRing R] (L : I → R) (A B : I) :=
  L (A+B)-L (A-B)-L (-A+B)+L (-A-B)

/-- Centred mixed difference at the two scaled offsets. -/
@[expose] def mark {R : Type} [CommRing R] (L : I → R) (C A B u : I) :=
  quad (fun t => L (C+t)) (A*u) (B*(u-1))

/-- Scaled combination of the endpoint sums using complementary affine coordinates. -/
@[expose] def axis (d a b y z u : I) := d*(-(a+b)*u+(y+z)*(u-1))

/-- Affine coordinate taking the two reference residues to zero and one. -/
@[expose] def offset (h e i : I) := (i-h)/(e-h)

theorem reset (eh : e≠h) (i : I) : i=h+(e-h)*offset h e i := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have a := div_mul_cancel₀ (i-h) (sub_ne_zero.mpr eh)
  unfold offset
  linear_combination -a

theorem Single.offsets (s : Single X Y h e i j) :
    offset h e i≠0 ∧ offset h e i≠1 ∧ offset h e j≠0 ∧ offset h e j≠1 ∧
    offset h e i≠offset h e j := by
  obtain ⟨eh,ih,jh,ie,je⟩ := s.distinct
  have x := reset eh i
  have y := reset eh j
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p
    rw [p,mul_zero,add_zero] at x
    exact ih x
  · intro p
    rw [p] at x
    exact ie (by linear_combination x)
  · intro p
    rw [p,mul_zero,add_zero] at y
    exact jh y
  · intro p
    rw [p] at y
    exact je (by linear_combination y)
  · intro p
    rw [p] at x
    exact s.ij (x.trans y.symm)

theorem half_gap (h e : I) : 2*(4*(e-h))=e-h := by
  rw [← mul_assoc,show (2:I)*4=1 by decide,one_mul]

theorem mark_value (hp : IsPrimitiveRoot ψ 7) (a b y z : I)
    {d : I} (gap : 2*d=e-h) (coord : i=h+(e-h)*u) :
    basis ψ h a b i * (wave ψ ((i-e)*y)-wave ψ ((i-e)*z)) =
      mark (wave ψ) (axis d a b y z u) (d*(b-a)) (d*(y-z)) u := by
  have hd : e=h+2*d := by linear_combination -gap
  have hi : i=h+2*d*u := by linear_combination coord-u*gap
  rw [basis_value hp,mark,quad]
  let A := d*(b-a)*u
  let B := d*(y-z)*(u-1)
  let C := axis d a b y z u
  have pa : C+(A+B)=a*(h-i)+(i-e)*y := by
    unfold A B C axis
    rw [hi,hd]
    ring
  have pb : C+(A-B)=a*(h-i)+(i-e)*z := by
    unfold A B C axis
    rw [hi,hd]
    ring
  have pc : C+(-A+B)=b*(h-i)+(i-e)*y := by
    unfold A B C axis
    rw [hi,hd]
    ring
  have pd : C+(-A-B)=b*(h-i)+(i-e)*z := by
    unfold A B C axis
    rw [hi,hd]
    ring
  change _=wave ψ (C+(A+B))-wave ψ (C+(A-B))-wave ψ (C+(-A+B))+wave ψ (C+(-A-B))
  rw [pa,pb,pc,pd,join hp,join hp,join hp,join hp]
  ring

/-- Sum of the mixed differences at two specified centres and offsets. -/
@[expose] def MarkSum {R : Type} [CommRing R] (L : I → R) (C D A B u v : I) :=
  mark L C A B u + mark L D A B v

theorem tail_iff (hp : IsPrimitiveRoot ψ 7) (eh : e≠h)
    (i j a b y z : I) {d : I} (gap : 2*d=e-h) :
    tailCost ψ (basis ψ h a b) e i j y=tailCost ψ (basis ψ h a b) e i j z ↔
    MarkSum (wave ψ) (axis d a b y z (offset h e i)) (axis d a b y z (offset h e j))
      (d*(b-a)) (d*(y-z)) (offset h e i) (offset h e j)=0 := by
  rw [MarkSum,← mark_value hp a b y z gap (reset eh i),
    ← mark_value hp a b y z gap (reset eh j),tailCost,tailCost]
  constructor <;> intro p <;> linear_combination p

theorem mark_price {R : Type} [CommRing R] (f : I → R) (C D A B u v : I) :
    (∑ l : I, ((MarkSum (deposit l) C D A B u v : ℤ) : R)*f l)=MarkSum f C D A B u v := by
  simp only [MarkSum,mark,quad,Int.cast_add,Int.cast_sub,add_mul,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,deposit_price]

theorem transfer_mark (hp : IsPrimitiveRoot ψ 7) {C D A B : I}
    (eq : MarkSum (wave ψ) C D A B u v=0) {R : Type} [CommRing R] (f : I → R) :
    MarkSum f C D A B u v=0 := by
  let c := fun l => MarkSum (deposit l) C D A B u v
  have mass : (∑ l : I,c l)=0 := by
    simpa [c,MarkSum,mark,quad] using mark_price (fun _ => (1:ℤ)) C D A B u v
  have null : spec ψ c 1=0 := by
    simp only [spec,c,mul_one]
    rw [mark_price]
    exact eq
  have val := spec_one_aug_zero ψ hp c null mass
  rw [← mark_price]
  change (∑ l : I,(c l:R)*f l)=0
  simp [val]

end RF.T41.Fourteen.Rows.Seven
