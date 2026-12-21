module

public import PEDenseProbe

public section
noncomputable section

/-! # The cost of the factorial-moment comparisons -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

variable {p : CellCase} (h : 4 ≤ p.H)
include h

theorem basic : scale p.n ≤ cellCharge p ∧ V p ≤ 4096*cellCharge p ∧
    p.H*d p ≤ 2^168*cellCharge p := by
  have hv := scale_le p h
  have hl := lower p h
  have hd : p.H*d p ≤ p.H*(2^161*L p) := Nat.mul_le_mul_left _ (d_upper p h)
  have hL : p.H*L p = 128*(p.H^2*(scale p.n+p.u+p.r)) := by
    unfold L CellCase.precision
    ring
  have h₁ : L p ≤ p.H*L p := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_left_comm] at hd
  have hs : scale p.n+p.u+p.r ≤ p.H^2*(scale p.n+p.u+p.r) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  unfold cellCharge V
  omega

theorem price : scale p.n + fee (request p p.n (d p)) ≤ 2^174 * cellCharge p := by
  have hb := basic h
  have h₁ : d p ≤ p.H*d p := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : p.ρ ≤ p.H*p.ρ := Nat.le_mul_of_pos_left _ (by omega)
  have h₃ : p.H*p.ρ ≤ cellCharge p := Nat.le_add_left _ _
  change scale p.n + ((p.H+1)*d p+(p.H+1)*p.ρ+10*p.H*d p) ≤ _
  rw [Nat.add_mul,Nat.add_mul, Nat.mul_assoc 10]
  omega

theorem bounds : p.u ≤ cellCharge p ∧ p.ρ ≤ cellCharge p ∧ p.r ≤ cellCharge p ∧
    p.H+1 ≤ cellCharge p := by
  have hb := basic h
  have hv := scale_le p h
  have h₁ : p.ρ ≤ p.H*p.ρ := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : p.H ≤ p.H^2 := Nat.le_self_pow (by decide) _
  have h₃ := Nat.mul_le_mul h₂ (show 2 ≤ scale p.n+p.u+p.r by unfold scale; omega)
  have h₄ : scale p.n+p.u+p.r ≤ p.H^2*(scale p.n+p.u+p.r) :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold cellCharge
  omega

end PolylogExtractors.Dense.Cells

end

/-! ## The long seed depends on the hidden entropy -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

structure Supply where
  C : ℕ
  hc : 1 ≤ C
  left : Comparison.Supply
  right : LongRead C

theorem supplied (h : StaggeredReads) : Nonempty Supply := by
  obtain ⟨left⟩ := Comparison.supply h
  obtain ⟨C,hc,_,b,e,r,Q,u,v⟩ := h
  exact ⟨⟨C,hc,left,⟨b,e,r,Q,u,v⟩⟩⟩

variable (p : CellCase) (C : ℕ)

abbrev span := C * V p * readRatio (V p) p.k₁
abbrev credit := p.k₁ - span p C - 40*L p
abbrev mid := credit p C - 8*V p
abbrev tailBits := p.k₁ - Layout.loss p - span p C

structure Sized (p : CellCase) (C : ℕ) : Prop where
  hn : 1 ≤ p.n
  x : p.k₁ ≤ p.n
  y : p.k₂ ≤ p.n
  le : p.k₁ ≤ p.k₂
  four : 4 ≤ p.H
  room : 100*span p C + 100*d p ≤ p.k₁

namespace Sized
variable {p C} (h : Sized p C)
include h

theorem base : p.u + p.r + 4 ≤ L p := by
  have := scale_le p h.four
  unfold scale at this
  omega

theorem available : p.u+p.r ≤ p.small := by
  have := h.room
  have := h.base
  have := big p
  unfold Context.small
  have := h.le
  omega

theorem early_key : max (10*span p C) (span p C+4*V p) ≤ p.small/4 := by
  have := h.room
  have := big p
  have := h.le
  unfold Context.small V
  omega

theorem read_room : p.small/4 ≤ p.k₁-p.u-V p ∧ 8*V p ≤ credit p C ∧
    credit p C ≤ p.k₁-span p C-V p ∧ Layout.loss p+span p C ≤ p.k₁ := by
  have := h.room
  have := h.base
  have := big p
  unfold Context.small V credit Layout.loss
  omega

theorem len : d p + (span p C + tailBits p C) = p.length .sum p.r := by
  have u := h.read_room.2.2.2
  unfold Layout.loss at u
  simp only [Context.length,Context.available,cond,tailBits,Layout.loss]
  omega

theorem shear_room : tailBits p C + last p ≤ mid p C := by
  have u : last p ≤ 4096 * L p := Shear.width_le (lower p h.four)
  have := h.read_room.2.2.2
  have := big p
  unfold tailBits mid credit V Layout.loss
  unfold Layout.loss at *
  omega

end Sized

end PolylogExtractors.Dense.Cells

end

/-! ## Reserving the labels and all the comparison bits -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

abbrev factor (C G : ℕ) := 1000*G*C
abbrev const (C G n₀ : ℕ) :=
  G*2^190 + ((factor C G)^2 + 10*factor C G)*4096 + n₀

variable {G C n₀ : ℕ} {p : CellCase}

structure Reserve (C G n₀ : ℕ) (p : CellCase) : Prop where
  comp : G*(2^190*cellCharge p) ≤ p.k₁
  label : 1000*G*span p C ≤ p.k₁
  high : n₀ ≤ p.k₁

theorem reserve (hc : 1 ≤ C) (hg : 8 ≤ G) (h : 4 ≤ p.H)
    (hk : const C G n₀ * cellCharge p ≤ p.k₁) : Reserve C G n₀ p := by
  have hl := basic h
  let T := factor C G
  have hv : 1 ≤ V p := Nat.mul_pos (by decide) (lower p h)
  have ht : 1 ≤ T := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hc
  have h₀ : 1 ≤ cellCharge p := by have := bounds h;omega
  rw [const,add_mul,add_mul,mul_assoc,mul_assoc _ 4096] at hk
  refine ⟨by omega,?_,(Nat.le_mul_of_pos_right _ h₀).trans (by omega)⟩
  have hi : (T^2 + 10*T)*V p ≤ p.k₁ :=
    (Nat.mul_le_mul_left _ hl.2.1).trans (show
       ((factor C G)^2+10*factor C G)*(4096*cellCharge p) ≤ p.k₁ by omega)
  rw [add_mul,mul_assoc 10] at hi
  have h₁ := Bill.rate hv ht (show 10*(T*V p) ≤ p.k₁ by omega)
    (Nat.mul_le_mul_right p.k₁ (show T^2*V p ≤ p.k₁ by omega))
  unfold span
  rwa [← mul_assoc,← mul_assoc]

end PolylogExtractors.Dense.Cells

end

/-! ## Consequences of the common threshold -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

namespace Reserve

variable {G C n₀ : ℕ} {p : CellCase} (r : Reserve C G n₀ p) (g : 8 ≤ G) (h : 4 ≤ p.H)
include r h

theorem head : 4*G ≤ p.k₁ := by
  have hl := (bounds h).2.2.2
  have hc : 4 ≤ 2^190 * cellCharge p := by omega
  rw [mul_comm]
  exact (Nat.mul_le_mul_left G hc).trans r.comp

theorem tests : 256*G*(scale p.n + fee (request p p.n (d p))) ≤ p.k₁ := by
  rw [mul_comm 256, mul_assoc]
  exact (Nat.mul_le_mul_left G (show
    256*(scale p.n + fee (request p p.n (d p))) ≤ 2^190*cellCharge p by
      have := price h
      omega)).trans r.comp

theorem times : 1000*(G*(p.H*d p)) ≤ p.k₁ := by
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left G (show
    1000*(p.H*d p) ≤ 2^190*cellCharge p by have := basic h; omega)).trans r.comp

include g

theorem basic_space : 100*span p C + 100*d p ≤ p.k₁ := by
  have hh := r.times h
  have hg := r.label
  rw [mul_assoc] at hg
  have ha : d p ≤ G*(p.H*d p) := (Nat.le_mul_of_pos_left _ (by omega : 0 < p.H)).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hb : span p C ≤ G*span p C := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem lose : span p C + 10*p.H*d p ≤ p.k₁/G := by
  have hh := r.times h
  have hg := r.label
  rw [mul_assoc] at hg
  apply (Nat.le_div_iff_mul_le (by omega : 0 < G)).mpr
  rw [mul_comm,mul_add,mul_assoc 10,Nat.mul_left_comm G 10]
  omega

omit h in
theorem small : cellCharge p ≤ p.k₁ :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^190)).trans
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < G)).trans r.comp)

end Reserve

end PolylogExtractors.Dense.Cells

end

/-! ## Sizing the field once for all dense inputs -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

structure Fits (γ : ℝ) (C G R : ℕ) (p : CellCase) : Prop where
  shape : Sized p C
  cost : Cost (request p p.n (d p)) R G p.k₁ (target p.n G)
  width : span p C + Dense.width γ p.n + (target p.n G + 10*p.H*d p) ≤ p.k₂
  bounds : cellCharge p ≤ p.n

variable {γ : ℝ} {G C R n₀ : ℕ}

theorem make_fits (hC : 1 ≤ C) (m : Margins γ G) (hs : Binary.Size R G n₀)
    (i : cellDomain γ (const C G n₀)) : Fits γ C G R i.val := by
  rcases i with ⟨p,hn,hx,hy,hd,h,hk⟩
  have hx' : p.k₁ ≤ p.n := by omega
  have e := reserve hC m.big h hk
  have h₀ := (e.head h).trans hx'
  have h₁ := m.retained (Δ:=0) h₀ (by simpa using hd)
  have h₂ := (e.lose m.big h).trans (Nat.div_le_div_right hx')
  obtain ⟨h₃,h₄⟩ := m.field_space hs h₀ (e.high.trans hx') le_rfl (Nat.le_succ _)
  have h₅ := e.basic_space m.big h
  have h₆ := (e.small m.big).trans hx'
  have h₇ : p.k₁ ≤ p.k₂ := by unfold target at h₁;omega
  change Fits _ _ _ _ p
  refine ⟨⟨hn,hx',hy,h₇,h,h₅⟩,
    ⟨⟨le_trans (by decide) m.big,h₃,h₄,hx',e.tests h⟩,?_,?_⟩,by omega,h₆⟩
  · change d p ≤ p.n
    omega
  exact (bounds h).2.2.2.trans (h₆.trans (Nat.le_self_pow (by decide) _))

end PolylogExtractors.Dense.Cells

end

/-! ## Two staggered reads padded at the entropy-dependent width -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

variable {p : CellCase} {C : ℕ} (h : Sized p C)

include h in
theorem Sized.vrange : 1 ≤ V p ∧ scale p.n ≤ V p := by
  have := lower p h.four
  have := scale_le p h.four
  unfold V
  omega

@[expose] def Sized.short : Comparison.Request :=
  ⟨(⟨p.n,p.small/4,V p,h.hn,(Nat.div_le_self _ _).trans ((min_le_left _ _).trans h.x),
    h.vrange.1⟩,span p C),h.vrange.2,h.early_key⟩

@[expose] def Sized.long : LongRequest :=
  ⟨⟨p.n,credit p C,V p,h.hn,(Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans h.x),
    h.vrange.1⟩,h.vrange.2,h.read_room.2.1⟩

namespace Supply
variable (a : Supply) (b : Sized p a.C)

@[expose] def label (σ : Word (early p)) (x : Word p.n) : Word (span p a.C) :=
  a.left.padded b.short (early p) σ x

@[expose] def middle : Word (span p a.C) → Word p.n → Word (mid p a.C) :=
  a.right.padded b.long (span p a.C)

theorem short_ok : Strong (a.label b) (p.small/4) (V p) := by
  apply a.left.padded_law (i := b.short)
  change 2^150*(20*L p) ≤ 2^160*L p
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

theorem long_ok : Strong (a.middle b) (credit p a.C) (V p) := by
  apply a.right.padded_law (i := b.long)
  exact Nat.mul_le_mul_left _ (Admit.mono_ratio (show credit p a.C ≤ p.k₁ by
    unfold credit;omega))

end Supply

end PolylogExtractors.Dense.Cells

end
