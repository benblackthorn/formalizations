module

public import RFT41C14SixImageCube

public section

/- Exact cubic comparison on three target omissions. The sign of d simply exchanges the last two
omissions. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

variable {i j k n c d s : I}

/-- Quadratic form in the differences from two selected residues. -/
def diffQ (i k n : I) := (n-i)^2+(n-i)*(n-k)+(n-k)^2

theorem cube_compare (ik : i ≠ k) (n : I) :
    (n-i)^3=(n-k)^3 ↔ diffQ i k n=0 := by
  have eq : (n-i)^3-(n-k)^3=(k-i)*diffQ i k n := by unfold diffQ; ring
  rw [← sub_eq_zero,eq,mul_eq_zero]
  exact or_iff_right (sub_ne_zero.mpr ik.symm)

theorem half_keys (j k : I) : ∃ c d : I, j=c+d ∧ k=c-d := by
  have seven : (7:I)=0 := by decide
  exact ⟨4*(j+k),4*(j-k),by linear_combination (-j)*seven,
    by linear_combination (-k)*seven⟩

theorem cubic_offsets (jk : j≠k) (cj : j=c+d) (ck : k=c-d) (nn : n=c+s) :
    (n-j)^3=(n-k)^3 ↔ s=3*d ∨ s= -(3*d) := by
  have seven : (7:I)=0 := by decide
  have eq : diffQ j k n = 3*((s-3*d)*(s- -(3*d))) := by
    unfold diffQ
    rw [cj,ck,nn]
    linear_combination (4*d^2)*seven
  rw [cube_compare jk,eq,mul_eq_zero,
    or_iff_right (show (3:I) ≠ 0 by decide),mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem other_marker (jk : j≠k) (ni : n≠i)
    (cj : j=c+d) (ck : k=c-d) (nn : n=c+s)
    (base : (n-j)^3=(n-k)^3) :
    (i-j)^3=(i-k)^3 ↔ i=c-s := by
  have e := (cube_compare jk n).mp base
  have delta : diffQ j k i - diffQ j k n = 3*(i-n)*(i-(c-s)) := by
    unfold diffQ
    rw [cj,ck,nn]
    ring
  rw [e,sub_zero] at delta
  have nz := mul_ne_zero (show (3:I)≠0 by decide) (sub_ne_zero.mpr ni.symm)
  rw [cube_compare jk,delta,mul_eq_zero,or_iff_right nz,sub_eq_zero]

theorem other_omission (jk : j≠k) (ik : i≠k) (ij : i≠j)
    (cj : j=c+d) (ck : k=c-d) (nn : n=c+s)
    (base : (n-j)^3=(n-k)^3) :
    (n-i)^3=(n-k)^3 ↔ i=c+3*s := by
  have e := (cube_compare jk n).mp base
  have delta : diffQ i k n - diffQ j k n = (i-j)*(i-(c+3*s)) := by
    unfold diffQ
    rw [cj,ck,nn]
    ring
  rw [e,sub_zero] at delta
  rw [cube_compare ik,delta,mul_eq_zero,or_iff_right (sub_ne_zero.mpr ij),sub_eq_zero]

theorem offset01 (ij : i≠j) (ik : i≠k) (jk : j≠k) (ni : n≠i) :
    ((n-j)^3=(n-k)^3 ∧ ((i-j)^3=(i-k)^3 ∨ (n-i)^3=(n-k)^3)) ↔
      ∃ c d s : I, j=c+d ∧ k=c-d ∧ n=c+s ∧
        (s=3*d ∨ s= -(3*d)) ∧ (i=c-s ∨ i=c+3*s) := by
  constructor
  · rintro ⟨base,more⟩
    obtain ⟨c,d,cj,ck⟩ := half_keys j k
    have nn : n=c+(n-c) := by ring
    exact ⟨c,d,n-c,cj,ck,nn,(cubic_offsets jk cj ck nn).mp base,
      more.imp (other_marker jk ni cj ck nn base).mp
        (other_omission jk ik ij cj ck nn base).mp⟩
  · rintro ⟨c,d,s,cj,ck,nn,pm,more⟩
    have base := (cubic_offsets jk cj ck nn).mpr pm
    exact ⟨base,more.imp (other_marker jk ni cj ck nn base).mpr
      (other_omission jk ik ij cj ck nn base).mpr⟩

end RF.T41.Fourteen.Rows.Six
