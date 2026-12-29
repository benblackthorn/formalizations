module

public import Cyc22EraseLiveThreeCofactors

public section

/- Pair the two complex equations with the same integral row. No complex
   scalar is reduced modulo eleven in this argument. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Half
open scoped BigOperators Classical
open Split.Dyad

theorem combine {u v w a b c d e f i j k : ℤ}
    (p : u*a+v*b+w*c=0) (r : u*d+v*e+w*f=0) (l x y z : ℂ) :
    tr u v w (l*tr i (a+i) (d+i) x y z)
      (l*tr j (b+j) (e+j) x y z) (l*tr k (c+k) (f+k) x y z) =
    ((u*i+v*j+w*k:ℤ):ℂ)*l*(x+y+z) := by
  calc
    _ = ((u*i+v*j+w*k:ℤ):ℂ)*l*(x+y+z) +
        ((u*a+v*b+w*c:ℤ):ℂ)*l*y + ((u*d+v*e+w*f:ℤ):ℂ)*l*z := by
          simp only [tr,Int.cast_add,Int.cast_mul]
          ring
    _ = _ := by rw [p,r,Int.cast_zero]; ring

variable {q : ℂ}

theorem cancel_columns {u v w : ℤ} (K : Axis → Axis → ℤ) (t s : Triad)
    (p : u*(K s.1 t.2.1-K s.1 t.1)+v*(K s.2.1 t.2.1-K s.2.1 t.1)+
         w*(K s.2.2 t.2.1-K s.2.2 t.1)=0)
    (r : u*(K s.1 t.2.2-K s.1 t.1)+v*(K s.2.1 t.2.2-K s.2.1 t.1)+
         w*(K s.2.2 t.2.2-K s.2.2 t.1)=0)
    (l x y z : ℂ) (g : Axis → ℂ)
    (h : ∀ i ∈ Triple.triple s, l*tr (K i t.1) (K i t.2.1) (K i t.2.2) x y z = g i) :
    tr u v w (g s.1) (g s.2.1) (g s.2.2) =
    ((u*K s.1 t.1 + v*K s.2.1 t.1 + w*K s.2.2 t.1:ℤ):ℂ)*l*(x+y+z) := by
  have eq := combine (i:=K s.1 t.1) (j:=K s.2.1 t.1) (k:=K s.2.2 t.1) p r l x y z
  simp only [sub_add_cancel] at eq
  rw [← h s.1 (by simp [Triple.triple]),← h s.2.1 (by simp [Triple.triple]),
    ← h s.2.2 (by simp [Triple.triple])]
  exact eq

theorem foreign_phase (hq : IsPrimitiveRoot q 22)
    (K : Axis → Axis → ℤ) (t s : Triad) (st : Separate s) {x y z L : ℂ}
    (empty : x+y+z=0) (lit : L ≠ 0)
    (h : ∀ i ∈ Triple.triple s, tau q * tr (K i t.1) (K i t.2.1) (K i t.2.2) x y z =
      L * chi q (-i)) : False := by
  let A (i : Axis) := K i t.2.1 - K i t.1
  let B (i : Axis) := K i t.2.2 - K i t.1
  obtain ⟨u,v,w,p,r,n,_⟩ := relation
    (a:=A s.1) (b:=A s.2.1) (c:=A s.2.2) (d:=B s.1) (e:=B s.2.1) (f:=B s.2.2)
    (x:=0) (y:=0) (z:=0) (by simp [tr]) (by simp [tr])
  have eq := cancel_columns K t s p r (tau q) x y z (fun i => L * chi q (-i)) h
  rw [empty,mul_zero] at eq
  have eq' : (u:ℂ)*chi q (-s.1) + (v:ℂ)*chi q (-s.2.1) +
      (w:ℂ)*chi q (-s.2.2) = 0 := by
    apply mul_left_cancel₀ lit
    rw [mul_zero,← eq]
    unfold tr
    ring
  obtain ⟨u0,v0,w0⟩ := three_powers hq st eq'
  exact n.elim (fun a => a u0) (fun b => b.elim (fun c => c v0) (fun d => d w0))

theorem common_phase (hq : IsPrimitiveRoot q 22) (K : Axis → Axis → ℤ) (t s : Triad)
    {x y z X Y Z : ℂ} (lit : x+y+z ≠ 0) (hot : X+Y+Z ≠ 0)
    (h : ∀ i ∈ Triple.triple s, tau q * tr (K i t.1) (K i t.2.1) (K i t.2.2) x y z =
      x+y+z)
    (g : ∀ i ∈ Triple.triple t, tau q * tr (K s.1 i) (K s.2.1 i) (K s.2.2 i) X Y Z =
      X+Y+Z) : False := by
  have m (i : Axis) (hi : i ∈ Triple.triple t) :
      tr (K s.1 i-K s.1 t.1) (K s.2.1 i-K s.2.1 t.1) (K s.2.2 i-K s.2.2 t.1) X Y Z=0 := by
    have e := mul_left_cancel₀ (tau_ne hq) ((g i hi).trans (g t.1 (by simp [Triple.triple])).symm)
    calc
      _ = tr (K s.1 i) (K s.2.1 i) (K s.2.2 i) X Y Z -
          tr (K s.1 t.1) (K s.2.1 t.1) (K s.2.2 t.1) X Y Z := by
        simp only [tr,Int.cast_sub]; ring
      _ = 0 := sub_eq_zero.mpr e
  obtain ⟨u,v,w,p,r,_,n⟩ := relation (m t.2.1 (by simp [Triple.triple]))
    (m t.2.2 (by simp [Triple.triple]))
  have eq := cancel_columns K t s p r (tau q) x y z (fun _ => x+y+z) h
  apply n hot
  apply no_rational hq (u:=u*K s.1 t.1+v*K s.2.1 t.1+w*K s.2.2 t.1)
  apply mul_right_cancel₀ lit
  rw [← eq]
  simp only [tr,Int.cast_add]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Half
end
