module

public import Cyc22TwelveFoldCubic
public import Cyc22TwelveFoldFour
public import Cyc22TwelveThreeCentres

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Fold

theorem no_offset (q : C22ProjectiveRoot) {S : Finset K} {z j : K}
    (hS : S.card = 4) (hz : z ≠ 0) (hj : z ≠ j) {d e : ℂ}
    (hw : ∀ x ∈ S, chi x - phase q z * chi (x-1) =
      d + e * phase q ((z-j)*x)) : False := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let A : ↥S → ℚ := fun x => digit x.val
  let B : ↥S → ℚ := fun x => digit (x.val - 1)
  let t : ↥S → K := fun x => (z-j) * x.val
  have ht : Function.Injective t := by
    intro x y h
    exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr hj) h)
  have he : e = 0 := by
    refine four_no_slope (I:=↥S) q (by rw [Fintype.card_coe,hS]) A B t ht (z:=z) (d:=d) ?_
    intro x
    simpa only [A,B,t,digit_complex] using hw x.val x.property
  have H (x : K) (hx : x ∈ S) :
      algebraMap ℚ ℂ (digit x : ℚ) - phase q z * algebraMap ℚ ℂ (digit (x-1) : ℚ) = d := by
    rw [digit_complex,digit_complex,hw x hx,he,zero_mul,add_zero]
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < S.card by rw [hS]; decide)
  have same (x : K) (hx : x ∈ S) :
      x^5 = y^5 ∧ (x-1)^5 = (y-1)^5 := by
    have hab := independent_pair q hz
      (a := (digit x : ℚ) - digit y) (b := (digit (x-1) : ℚ) - digit (y-1)) (by
        rw [map_sub,map_sub]
        calc
          _ = (algebraMap ℚ ℂ (digit x : ℚ) - phase q z * algebraMap ℚ ℂ (digit (x-1) : ℚ))
              - (algebraMap ℚ ℂ (digit y : ℚ) -
                 phase q z * algebraMap ℚ ℂ (digit (y-1) : ℚ)) := by ring
          _ = 0 := by rw [H x hx,H y hy,sub_self])
    exact ⟨digit_power (sub_eq_zero.mp hab.1),digit_power (sub_eq_zero.mp hab.2)⟩
  exact no_constant_pair hS (y^5) ((y-1)^5)
    (fun x hx => (same x hx).1) (fun x hx => (same x hx).2)

theorem no_first (q : C22ProjectiveRoot) {S : Finset K} {h k : K}
    (hS : S.card = 4) (h0 : h ≠ 0) (hk : h ≠ k) : ¬ waves q S h k h := by
  rintro ⟨d,e,H⟩
  refine no_offset q hS h0 hk (d:=d) (e:=e) ?_
  intro x hx
  apply mul_left_cancel₀ (phase_ne q (-(x*h)))
  rw [H x hx,mul_add,mul_comm d,mul_left_comm _ e,← phase_add,
    show -(x*h)+(h-k)*x = -(x*k) by ring]

theorem no_second (q : C22ProjectiveRoot) {S : Finset K} {h k : K}
    (hS : S.card = 4) (k0 : k ≠ 0) (hk : h ≠ k) : ¬ waves q S h k k := by
  rintro ⟨d,e,H⟩
  apply no_first q hS k0 (Ne.symm hk)
  exact ⟨e,d,fun x hx => (H x hx).trans (add_comm _ _)⟩

theorem physical_zero_centre (q : C22ProjectiveRoot) (p : Masks) :
    p ∈ branch q 7 1 ↔ Fits p ∧
      ∃ (r : RowFrame p.1) (c : ColumnFrame p.2),
        pattern (c.left r.w) (c.right r.w) (c.bias r.w) 0 ∧
        waves q r.omissions (c.left r.w) (c.right r.w) 0 := by
  rw [physical_three_centres]
  constructor
  · rintro ⟨hf,r,c,z,hz,hw⟩
    obtain ⟨h0,k0,hk⟩ := c.separated r.unit
    rcases hz.1 with e | e | e
    · exact ⟨hf,r,c,e ▸ hz,e ▸ hw⟩
    · exact (no_first q r.omitted_size h0 hk (e ▸ hw)).elim
    · exact (no_second q r.omitted_size k0 hk (e ▸ hw)).elim
  · rintro ⟨hf,r,c,hz,hw⟩
    exact ⟨hf,r,c,0,hz,hw⟩

end Fold

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
