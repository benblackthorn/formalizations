module

public import RFT41C14SixOffsets
public import RFT41C14SixImage

public section

/- A disjoint dyad does not admit a same-member matching: the two translated images have to
cross. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

variable {X Y M N : Finset I} {h i j n c d : I}

theorem no_same_key (ij : i≠j) {x : I} (xh : x≠h) (n : I) :
    exponentAt h i n x ≠ exponentAt h j n x := by
  intro eq
  apply mul_ne_zero (sub_ne_zero.mpr xh.symm) (sub_ne_zero.mpr ij)
  unfold exponentAt at eq
  linear_combination eq

theorem exact_image2 (y2 : Y.card=2) (out : h ∉ Y)
    (ij : i ≠ j) (ci : i=c+d) (cj : j=c-d) :
    sameImage Y h i j n ↔ (∑ y ∈ Y,y)=2*h ∧ n=c := by
  obtain ⟨x,y,xy,pair⟩ := Finset.card_eq_two.mp y2
  have xh : x≠h := fun e => out (by rw [← e,pair]; simp)
  have yh : y≠h := fun e => out (by rw [← e,pair]; simp)
  have sum : (∑ z ∈ Y,z) = x+y := by
    rw [pair,Finset.sum_insert (by simp [xy]),Finset.sum_singleton]
  rw [sum]
  unfold sameImage
  rw [pair,Finset.image_insert,Finset.image_singleton,Finset.image_insert,
    Finset.image_singleton]
  constructor
  · intro eq
    have a : exponentAt h i n x = exponentAt h j n y := by
      have m : exponentAt h i n x ∈
          ({exponentAt h j n x,exponentAt h j n y} : Finset I) := by rw [← eq]; simp
      rw [Finset.mem_insert,Finset.mem_singleton] at m
      exact m.resolve_left (no_same_key ij xh n)
    have b : exponentAt h i n y = exponentAt h j n x := by
      have m : exponentAt h i n y ∈
          ({exponentAt h j n x,exponentAt h j n y} : Finset I) := by rw [← eq]; simp
      rw [Finset.mem_insert,Finset.mem_singleton] at m
      exact m.resolve_right (no_same_key ij yh n)
    unfold exponentAt at a b
    constructor
    · apply mul_right_cancel₀ (sub_ne_zero.mpr ij)
      linear_combination -a - b
    · apply mul_left_cancel₀ (mul_ne_zero (show (2:I)≠0 by decide) (sub_ne_zero.mpr xy))
      rw [ci,cj] at a b
      linear_combination a - b
  · rintro ⟨e,nc⟩
    rw [nc]
    have a : exponentAt h i c x = exponentAt h j c y := by
      unfold exponentAt
      rw [ci,cj]
      linear_combination (-d)*e
    have b : exponentAt h i c y = exponentAt h j c x := by
      unfold exponentAt
      rw [ci,cj]
      linear_combination (-d)*e
    rw [a,b]
    ext t
    simp [or_comm]

theorem off_center (ij : i≠j) (ci : i=c+d) (cj : j=c-d)
    (marker : n=c ∨ n=c+3*d ∨ n=c-3*d) : n≠i ∧ n≠j := by
  have live : d≠0 := fun eq => ij (by rw [ci,cj,eq,add_zero,sub_zero])
  have twice := mul_ne_zero (show (2:I)≠0 by decide) live
  have four := mul_ne_zero (show (4:I)≠0 by decide) live
  rw [ci,cj]
  rcases marker with a|a|a <;> rw [a]
  · exact ⟨fun e => live (by linear_combination -e),
      fun e => live (by linear_combination e)⟩
  · exact ⟨fun e => twice (by linear_combination e),
      fun e => four (by linear_combination e)⟩
  · exact ⟨fun e => four (by linear_combination -e),
      fun e => twice (by linear_combination -e)⟩

theorem exact_image3_shift (y3 : Y.card=3) (out : h ∉ Y)
    (ij : i≠j) (ci : i=c+d) (cj : j=c-d) (ni : n≠i) (nj : n≠j) :
    sameImage Y h i j n ↔ (∑ y ∈ Y,y)=3*h ∧ n ∈ ({c+3*d,c-3*d} : Finset I) := by
  have nn : n=c+(n-c) := by ring
  rw [exact_image3 y3 out ij ni nj,cubic_offsets ij ci cj nn,
    Finset.mem_insert,Finset.mem_singleton]
  have a : n-c=3*d ↔ n=c+3*d :=
    ⟨fun e => by linear_combination e,fun e => by linear_combination e⟩
  have b : n-c= -(3*d) ↔ n=c-3*d :=
    ⟨fun e => by linear_combination e,fun e => by linear_combination e⟩
  rw [a,b]

end RF.T41.Fourteen.Rows.Six
