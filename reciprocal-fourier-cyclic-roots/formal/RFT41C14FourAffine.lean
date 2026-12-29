module

public import RFT41C14FourDyad
public import Mathlib.Data.Finset.Card

public section

/- A four-key set over F7 is normalized by its complementary triple. Only the scalar affine
coordinate and the two complementary degree patterns use the seven-element type. No mask is
evaluated. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Four

private theorem hole_triple (H : Finset I) (hc : H.card = 3) :
    ∃ a h : I, h ≠ 0 ∧
      (H = {a,a+h,a+2*h} ∨ H = {a,a+h,a+3*h}) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp hc
  let h := b-a
  let z := (c-a)/h
  have hn : h ≠ 0 := sub_ne_zero.mpr ab.symm
  have hb : b = a+h := by unfold h; ring
  have hz : c = a+z*h := by
    unfold z
    rw [div_mul_cancel₀ _ hn]
    ring
  -- Distinct affine coordinates 0,1,z. The three AP placements are
  -- z=2, z=-1 and 2z=1. Interchanging the first two keys swaps 3,-2.
  have cases7 : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = -1 ∨ 2*i = 1 ∨
      i = 3 ∨ i = -2 := by decide
  rcases cases7 z with e|e|e|e|e|e|e
  · rw [e,zero_mul,add_zero] at hz
    exact (ac hz.symm).elim
  · rw [e,one_mul] at hz
    exact (bc (hb.trans hz.symm)).elim
  · refine ⟨a,h,hn,Or.inl ?_⟩
    rw [hb,hz,e]
  · refine ⟨c,h,hn,Or.inl ?_⟩
    have h1 : c+h = a := by rw [hz,e]; ring
    have h2 : c+2*h = b := by rw [hz,e,hb]; ring
    rw [h1,h2]
    ext i
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨a,c-a,sub_ne_zero.mpr ac.symm,Or.inl ?_⟩
    have h1 : a+(c-a) = c := by ring
    have h2 : a+2*(c-a) = b := by
      rw [hb,hz]
      linear_combination h * e
    rw [h1,h2]
    ext i
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨a,h,hn,Or.inr ?_⟩
    rw [hb,hz,e]
  · refine ⟨b,-h,neg_ne_zero.mpr hn,Or.inr ?_⟩
    have h1 : b+ -h = a := by rw [hb]; ring
    have h2 : b+3*(-h) = c := by rw [hb,hz,e]; ring
    rw [h1,h2]
    ext i
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

private theorem pull_compl (r h : I) (hh : h ≠ 0) (e : ℕ) (j k l : I)
    (rule : ∀ i : I, (¬ (i=j ∨ i=k ∨ i=l)) ↔
      i=0 ∨ i=1 ∨ i=2 ∨ i=(e:I)) :
    ({r+j*h,r+k*h,r+l*h} : Finset I)ᶜ =
      {r,r+h,r+2*h,r+(e:I)*h} := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  ext x
  let i := (x-r)/h
  have xi : x = r+i*h := by
    unfold i
    rw [div_mul_cancel₀ _ hh]
    ring
  have iff_at (u : I) : x = r+u*h ↔ i=u := by
    constructor
    · intro he
      exact mul_right_cancel₀ hh (add_left_cancel (xi.symm.trans he))
    · intro he
      exact xi.trans (by rw [he])
  have iff0 : x=r ↔ i=0 := by simpa using iff_at 0
  have iff1 : x=r+h ↔ i=1 := by simpa using iff_at 1
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,iff_at,iff0,iff1]
  exact rule i

/-- The exponent pattern of a disjoint pair of row dyads, with the
translation and nonzero slope explicit. -/
theorem affine_four (P : Finset I) (hc : P.card = 4) :
    ∃ (r h : I) (e : ℕ), h ≠ 0 ∧ (e=3 ∨ e=4) ∧
      P = {r,r+h,r+2*h,r+(e:I)*h} := by
  have hs : (Pᶜ : Finset I).card = 3 := by
    rw [Finset.card_compl,hc,show Fintype.card I = 7 by decide]
  obtain ⟨a,h,hn,H⟩ := hole_triple Pᶜ hs
  rcases H with H | H
  · let r := a+3*h
    refine ⟨r,h,3,hn,Or.inl rfl,?_⟩
    have c := pull_compl r h hn 3 (-3) (-2) (-1) (by decide)
    rw [show r+(-3)*h=a by unfold r; ring,
        show r+(-2)*h=a+h by unfold r; ring,
        show r+(-1)*h=a+2*h by unfold r; ring,← H,compl_compl] at c
    exact c
  · let r := a-h
    refine ⟨r,-h,4,neg_ne_zero.mpr hn,Or.inr rfl,?_⟩
    have c := pull_compl r (-h) (neg_ne_zero.mpr hn) 4 (-1) (-2) (-4) (by decide)
    rw [show r+(-1)*(-h)=a by unfold r; ring,
        show r+(-2)*(-h)=a+h by unfold r; ring,
        show r+(-4)*(-h)=a+3*h by unfold r; ring,← H,compl_compl] at c
    exact c

end RF.T41.Fourteen.Rows.Four
