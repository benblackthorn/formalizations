module

public import RFT41C14FiveGenerator

public section

/- On the ordered (3,2) by (4,1) case with disjoint row supports, no additional hypothesis on
unknown coefficients is used. The short bit remains independent of the majority bit. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {q ψ : ℂ} {X Y M : Finset I} {a b i j k n y z : I}

/-- The singleton must be a double; its two equations reduce to
the vanishing of the sum of two integral alternants. -/
theorem border_iff (hq : IsPrimitiveRoot q 14) (sep : Disjoint X Y)
    (x3 : X.card=3) (m4 : M.card=4) (yz : y≠z) (short : Y={y,z})
    (fr : Frame (X ∪ Y) M a b i j k) (n : I) :
    Signed (-q) X Y M {n} ↔ n ∈ M ∧
      alt (wave (-q)) a b y (n-i) (n-j) (n-k) +
      alt (wave (-q)) a b z (n-i) (n-j) (n-k) = 0 := by
  have hp := seven_root hq
  have dim : (X ∪ Y).card=M.card+1 := by
    rw [Finset.card_union_of_disjoint sep,x3,short,m4,
      Finset.card_insert_of_notMem (by simp [yz]),Finset.card_singleton]
  let F := gen (-q) a b n i j k
  have lng := long_zero hp fr n
  rw [signed_line hq sep dim F (gen_live hp fr n) lng n]
  have val : rowSum (-q) Y F n =
      alt (wave (-q)) a b y (n-i) (n-j) (n-k) +
      alt (wave (-q)) a b z (n-i) (n-j) (n-k) := by
    unfold F
    rw [two_sum yz short,marked_value hp,marked_value hp]
  by_cases h : n ∈ M
  · have zero : rowSum (-q) (X ∪ Y) F n=0 := lng n h
    rw [zero,← val]
    constructor
    · intro e
      exact ⟨h,(mul_eq_zero.mp e.symm).resolve_left (by norm_num)⟩
    · intro e
      rw [e.2,mul_zero]
  · have integral : InOrder (-q) (rowSum (-q) Y F n) := by
      rw [two_sum yz short]
      exact ((gen_integral hp a b n i j k y).mul (power_order (-q) (y*n)) hp).add
        ((gen_integral hp a b n i j k z).mul (power_order (-q) (z*n)) hp)
    constructor
    · intro e
      exact (spectral_odd hp fr n h ⟨_,integral,e⟩).elim
    · intro e
      exact (h e.1).elim

private def coeffs (a b x i j k l : I) : ℤ :=
  alt (fun t => if l=t then 1 else 0) a b x i j k

private theorem eval_coeffs {R : Type} [CommRing R] (f : I → R)
    (a b x i j k : I) :
    (∑ l : I, (coeffs a b x i j k l : R) * f l) = alt f a b x i j k := by
  have deposit (t : I) :
      (∑ l : I, ((if l=t then (1:ℤ) else 0 : ℤ) : R) * f l) = f t := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro l _ ne
      simp [ne]
    · simp
  simp only [coeffs,alt,Int.cast_add,Int.cast_sub,add_mul,sub_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,deposit]

/-- This is an integer coefficient implication first. Both determinant
words have augmentation zero. The field powers below are moments of
that identically zero word, not a hypothesis on a modular evaluation. -/
theorem van_moment (hp : IsPrimitiveRoot ψ 7)
    (h : alt (wave ψ) a b y i j k + alt (wave ψ) a b z i j k=0) (d : ℕ) :
    alt (fun x : I => x^d) a b y i j k + alt (fun x : I => x^d) a b z i j k=0 := by
  let c := fun l => coeffs a b y i j k l + coeffs a b z i j k l
  have mass (x : I) : (∑ l : I, coeffs a b x i j k l)=0 := by
    simpa [alt] using eval_coeffs (fun _ => (1:ℤ)) a b x i j k
  have em : (∑ l : I, c l)=0 := by
    simp only [c,Finset.sum_add_distrib,mass,add_zero]
  have zero : spec ψ c 1=0 := by
    simp only [spec,c,mul_one,Int.cast_add,add_mul,Finset.sum_add_distrib]
    rw [eval_coeffs,eval_coeffs]
    exact h
  have eq := spec_one_aug_zero ψ hp c zero em
  calc
    _ = ∑ l : I, (c l : I) * l^d := by
      simp only [c,Int.cast_add,add_mul,Finset.sum_add_distrib]
      rw [eval_coeffs,eval_coeffs]
    _ = _ := by simp [eq]

/-- Products have the same ordering on both sides. -/
@[expose] def vand (a b x : I) := (b-a)*(x-a)*(x-b)

theorem third (a b x i j k : I) :
    alt (fun t : I => t^3) a b x i j k=3*vand a b x*vand i j k := by
  unfold alt vand
  ring

theorem fourth (a b x i j k : I) :
    alt (fun t : I => t^4) a b x i j k=
      4*vand a b x*vand i j k*(a+b+x)*(i+j+k) := by
  unfold alt vand
  ring

end RF.T41.Fourteen.Rows.Five
