module

public import RFT41C14SixCoset

public section

/- Signed zero ↔ equality of the translated image sets, then those image sets ↔ a mean condition
and one cubic equality. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

variable {Y : Finset I} {h i j n : I}

theorem sum_image3 (y3 : Y.card=3) (h : I) (ni : n≠i) :
    (∑ x ∈ Y.image (exponentAt h i n), x) =
      3*(h*i) + (∑ x ∈ Y, x)*(n-i) := by
  rw [Finset.sum_image (fun _ _ _ _ e => exp_inj h ni e)]
  have eq (x : I) : exponentAt h i n x = h*i+x*(n-i) := by
    unfold exponentAt
    ring
  simp only [eq,Finset.sum_add_distrib,Finset.sum_const,y3,nsmul_eq_mul,Nat.cast_ofNat,
    Finset.sum_mul]

theorem image_mean (y3 : Y.card=3) (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (same : sameImage Y h i j n) : (∑ x ∈ Y,x)=3*h := by
  have e := sum_image3 y3 h ni
  unfold sameImage at same
  rw [same,sum_image3 y3 h nj] at e
  apply mul_right_cancel₀ (sub_ne_zero.mpr ij)
  linear_combination e

theorem image_cube {c : I} (cub : ∀ x, x ∈ Y ↔ (x-h)^3=c)
    (ni : n≠i) (t : I) :
    t ∈ Y.image (exponentAt h i n) ↔ (t-h*n)^3=c*(n-i)^3 := by
  have inj := exp_inj h ni
  obtain ⟨x,rfl⟩ := Finite.surjective_of_injective inj t
  have mem : exponentAt h i n x ∈ Y.image (exponentAt h i n) ↔ x ∈ Y := by
    constructor
    · intro hx
      obtain ⟨u,hu,e⟩ := Finset.mem_image.mp hx
      exact inj e ▸ hu
    · intro hx
      exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have sub : exponentAt h i n x - h*n = (x-h)*(n-i) := by
    unfold exponentAt
    ring
  rw [mem,cub x,sub,mul_pow]
  exact ⟨fun eq => by rw [eq],fun eq =>
    mul_right_cancel₀ (pow_ne_zero 3 (sub_ne_zero.mpr ni)) eq⟩

theorem exact_image3 (y3 : Y.card=3) (out : h ∉ Y)
    (ij : i≠j) (ni : n≠i) (nj : n≠j) :
    sameImage Y h i j n ↔ (∑ x ∈ Y,x)=3*h ∧ (n-i)^3=(n-j)^3 := by
  constructor
  · intro same
    have mid := image_mean y3 ij ni nj same
    obtain ⟨c,nc,cub⟩ := cube_fibre y3 out mid
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < Y.card by rw [y3]; norm_num)
    let t := exponentAt h i n x
    have m : t ∈ Y.image (exponentAt h i n) := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    have a := (image_cube cub ni t).mp m
    unfold sameImage at same
    rw [same] at m
    have b := (image_cube cub nj t).mp m
    exact ⟨mid,mul_left_cancel₀ nc (a.symm.trans b)⟩
  · rintro ⟨mid,eq⟩
    obtain ⟨c,_,cub⟩ := cube_fibre y3 out mid
    unfold sameImage
    ext t
    rw [image_cube cub ni,image_cube cub nj,eq]

end RF.T41.Fourteen.Rows.Six
