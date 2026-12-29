module

public import Cyc22EraseSplitMeasure
public import Cyc22EraseSplitSharedRows

public section

/- Cramer's expansion without dividing by a minor. Only the
   physical nonzero amplitude at the third input will cancel. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
open scoped BigOperators Classical
open Dyad
open Trace

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Character minor on the first two positions and both fixed frequencies. -/
@[expose] def minor (q : ℂ) (p : Frame) :=
  chi q (p.m*p.a)*chi q (p.n*p.b) - chi q (p.m*p.b)*chi q (p.n*p.a)

/-- Three-term character row weighted by the coefficients at the selected positions. -/
@[expose] def row (q : ℂ) (p : Frame) (C : Key → ℂ) (j : F) :=
  chi q (j*p.a)*C p.a + chi q (j*p.b)*C p.b + chi q (j*p.c)*C p.c

theorem expansion_row (hq : IsPrimitiveRoot q 22) (p : Frame) (C : Key → ℂ) (j : F) :
    minor q p * row q p C j =
      C p.c * alternant q p j +
      (chi q (j*p.a)*chi q (p.n*p.b) - chi q (j*p.b)*chi q (p.n*p.a))*row q p C p.m +
      (chi q (p.m*p.a)*chi q (j*p.b) - chi q (p.m*p.b)*chi q (j*p.a))*row q p C p.n := by
  simp only [row,minor,alternant,alt,chi_add hq]
  ring

theorem eliminated (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (b : Bool) (p : Frame) (sites : layer V b = {p.a,p.b,p.c})
    (vm : p.m ∈ vacant A) (vn : p.n ∈ vacant A) (j : F) :
    minor q p * shortWave q (component x b) j =
      component x b p.c * alternant q p j := by
  have read (i : F) : shortWave q (component x b) i = row q p (component x b) i :=
    three_read hq hx b p.a p.b p.c p.ab p.ac p.bc sites i
  have e := expansion_row hq p (component x b) j
  rw [← read j,← read p.m,← read p.n,empty_key hq hx b p.m vm,empty_key hq hx b p.n vn] at e
  simpa using e

theorem measured (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (b d : Bool) (p : Frame) (sites : layer V b = {p.a,p.b,p.c})
    (vm : p.m ∈ vacant A) (vn : p.n ∈ vacant A) (h : F) (hh : shared A = {h})
    (y : F) (yl : y ∉ layer V (!b)) (ys : y ∉ layer V b) :
    minor q p * stripe q x b d h +
      (2 * component x b p.c) * test q p ((layer Aᶜ d).erase h) h y = 0 := by
  let P : Finset F := (layer Aᶜ d).erase h
  let f (j : F) := minor q p * (chi q (y*h) * (chi q (-(y*j)) * stripe q x b d j))
  have hit : h ∈ layer Aᶜ d := same_bit (A := A) d h (by rw [hh]; exact Finset.mem_singleton_self h)
  have first : f h = minor q p * stripe q x b d h := by
    have e : chi q (y*h) * chi q (-(y*h)) = 1 := by
      rw [← chi_add hq,add_neg_cancel]
      simp [chi]
    unfold f
    rw [← mul_assoc (chi q (y*h)),e,one_mul]
  have later : (∑ j ∈ P, f j) = (2*component x b p.c) * test q p P h y := by
    unfold test
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold f
    rw [stripe_pair hq hx b d j (single_exclusive d h hh j hj)]
    have e : chi q (-(((j:F)-h)*y)) = chi q (y*h) * chi q (-(y*(j:F))) := by
      rw [← chi_add hq,show -(((j:F)-h)*y) = y*h + -(y*(j:F)) by ring]
    calc
      _ = 2 * (chi q (y*h) * chi q (-(y*(j:F)))) *
        (minor q p * shortWave q (component x b) j) := by ring
      _ = _ := by rw [eliminated hq hx b p sites vm vn j,e]; ring
  have ins : insert h P = layer Aᶜ d := Finset.insert_erase hit
  calc
    _ = ∑ j ∈ insert h P, f j := by
      rw [Finset.sum_insert (show h ∉ P from Finset.notMem_erase _ _),first,later]
    _ = 0 := by
      rw [ins]
      unfold f
      erw [← Finset.mul_sum,← Finset.mul_sum,stripe_sum hq hx b d y yl,on_bit hx b y ys]
      ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
end
