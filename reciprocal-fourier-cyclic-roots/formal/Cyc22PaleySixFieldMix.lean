module

public import Cyc22PaleySixFieldWord

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- List of sums taking one entry from each of the two lists. -/
@[expose] def mix (v : List F) : List F → List F
  | [] => []
  | x::u => v.map (fun y => x+y) ++ mix v u

theorem mix_length (u v : List F) : (mix v u).length = u.length * v.length := by
  induction u with
  | nil => simp [mix]
  | cons x t ih => simp only [mix,List.length_append,List.length_map,List.length_cons,ih]; ring

/-- Iterated evaluation of a two-variable function on the two lists. -/
@[expose] def view {R : Type} [AddCommMonoid R] (u v : List F) (f : F → F → R) : R :=
  readAt (fun x => readAt (f x) v) u

variable {R : Type} [CommRing R]

theorem read_mix (f : F → R) (v u : List F) :
    readAt f (mix v u) = view u v (fun x y => f (x+y)) := by
  have h (x : F) : readAt f (v.map (fun y => x+y)) = readAt (fun y => f (x+y)) v := by
    induction v <;> simp_all only [readAt,List.map_nil,List.map_cons]
  unfold view
  induction u with
  | nil => rfl
  | cons x t ih => rw [mix,read_append,h,ih,readAt]

theorem read_left (u : List F) (a : R) (g : F → R) :
    readAt (fun x => a * g x) u = a * readAt g u := by
  induction u <;> simp_all only [readAt,mul_add,mul_zero]

theorem read_right (u : List F) (g : F → R) (a : R) :
    readAt (fun x => g x * a) u = readAt g u * a := by
  induction u <;> simp_all only [readAt,add_mul,zero_mul]

theorem view_product (u v : List F) (f g : F → R) :
    view u v (fun x y => f x * g y) = readAt f u * readAt g v := by
  simp only [view,read_left,read_right]

theorem wave_mix (q : C22ProjectiveRoot) (v u : List F) :
    readAt (capWave q) (mix v u) = readAt (capWave q) u * readAt (capWave q) v := by
  simp only [read_mix,capWave_add,view_product]

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
