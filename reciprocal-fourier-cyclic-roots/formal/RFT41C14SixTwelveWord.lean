module

public import RFT41C14SixTwelveLine

public section

/- The two strict contributions form a literal integer cyclic word. An exact zero gives all
coefficient moments, including the sixth, not by extending a divided jet to order six. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {R : Type*} [CommRing R] {a b x y i j k d : I}

/-- Sum of coefficients against the given wave values. -/
def observe12 (f : I → ℤ) (w : I → R) : R := ∑ z : I,(f z : R)*w z

/-- Difference of indicators at two opposite shifts. -/
def shiftWord (s t z : I) := keyPrice (s+t) z - keyPrice (s-t) z

/-- Alternating combination of shifted indicator differences. -/
def rowWord (a b x i j k d z : I) :=
  alt12 (fun s => shiftWord s (d*x) z) a b x i j k

/-- Difference between function values at opposite shifts. -/
def shiftValue (w : I → R) (s t : I) := w (s+t)-w (s-t)

/-- Difference of powers at opposite shifts. -/
@[expose] def shiftPower (m : ℕ) (t s : I) := (s+t)^m-(s-t)^m

theorem observe_shift (s t : I) (w : I → R) :
    observe12 (shiftWord s t) w = shiftValue w s t := by
  have single (s : I) : observe12 (keyPrice s) w = w s := by
    unfold observe12
    rw [Finset.sum_eq_single s]
    · simp [keyPrice]
    · intro z _ ne
      simp [keyPrice,ne]
    · simp
  have eq : observe12 (shiftWord s t) w =
      observe12 (keyPrice (s+t)) w - observe12 (keyPrice (s-t)) w := by
    simp only [observe12,shiftWord,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  rw [eq,single,single,shiftValue]

theorem observe_row (a b x i j k d : I) (w : I → R) :
    observe12 (rowWord a b x i j k d) w =
    alt12 (fun s => shiftValue w s (d*x)) a b x i j k := by
  have eq : observe12 (rowWord a b x i j k d) w =
      alt12 (fun s => observe12 (shiftWord s (d*x)) w) a b x i j k := by
    simp only [observe12,rowWord,alt12,Int.cast_add,Int.cast_sub,
      add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [eq]
  simp only [observe_shift]

theorem row_mass (a b x i j k d : I) :
    (∑ z : I,rowWord a b x i j k d z)=0 := by
  simpa [observe12,alt12,shiftValue] using
    observe_row a b x i j k d (fun _ => (1:ℤ))

theorem row_spec (hp : IsPrimitiveRoot ψ 7) (a b x i j k d : I) :
    spec ψ (rowWord a b x i j k d) 1=response12 ψ a b x i j k d := by
  have phase (s t : I) : shiftValue (wave ψ) s t =
      wave ψ s * oddWave ψ t := by
    rw [shiftValue,sub_eq_add_neg s t,join hp,join hp,oddWave,mul_sub]
  have e : spec ψ (rowWord a b x i j k d) 1 =
      observe12 (rowWord a b x i j k d) (wave ψ) := by
    simp only [spec,mul_one,observe12]
  rw [e,observe_row,response12]
  simp only [alt12,phase]
  ring

theorem test12 (hp : IsPrimitiveRoot ψ 7)
    (zero : response12 ψ a b x i j k d + response12 ψ a b y i j k d=0)
    (m : ℕ) :
    alt12 (shiftPower m (d*x)) a b x i j k +
    alt12 (shiftPower m (d*y)) a b y i j k=0 := by
  let u := rowWord a b x i j k d
  let v := rowWord a b y i j k d
  let f := fun z => u z + v z
  have eq : spec ψ f 1 = spec ψ u 1 + spec ψ v 1 := by
    simp only [spec,f,Int.cast_add,add_mul,Finset.sum_add_distrib]
  have val : spec ψ f 1=0 := by
    rw [eq]
    unfold u v
    rw [row_spec hp,row_spec hp,zero]
  have mass : (∑ z,f z)=0 := by
    simp only [f,u,v,Finset.sum_add_distrib,row_mass,add_zero]
  have all := spec_one_aug_zero ψ hp f val mass
  let w := fun z : I => z^m
  have pair : observe12 u w + observe12 v w = 0 := by
    unfold observe12
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero ?_
    intro z _
    have e : u z+v z=0 := all z
    rw [← add_mul,← Int.cast_add,e,Int.cast_zero,zero_mul]
  unfold u v at pair
  rw [observe_row,observe_row] at pair
  exact pair

end RF.T41.Fourteen.Rows.Six
