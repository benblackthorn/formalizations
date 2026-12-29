module

public import RFT41C14SixTwelveChart

public section

/- Same-q marked difference for incidence (1,2). I,J,K below are c minus the actual omitted
target keys. -/
open RF.T41.Fourteen.Rows.Four renaming wave_ne → wave_live

noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {q ψ : ℂ} {X Y M N : Finset I} {h a b c d x y i j k : I}

/-- Alternating sum over the six permutations of three frequency labels. -/
@[expose] def alt12 {R : Type*} [CommRing R] (w : I → R) (a b x i j k : I) : R :=
  (w (a*j+b*k+x*i)-w (a*k+b*j+x*i)) +
  (w (a*k+b*i+x*j)-w (a*i+b*k+x*j)) +
  (w (a*i+b*j+x*k)-w (a*j+b*i+x*k))

/-- Product of an odd wave and the alternating wave sum. -/
@[expose] def response12 (ψ : ℂ) (a b x i j k d : I) :=
  oddWave ψ (d*x)*alt12 (wave ψ) a b x i j k

theorem gain12 (hp : IsPrimitiveRoot ψ 7) (h c a b x i j k : I) :
    Five.atom ψ (Five.wedge ψ (h+a) (h+b) (c-(c-j)) (c-(c-k))) (c-i) (h+x)
      * wave ψ (x*c) =
    wave ψ (h*(i+j+k-c)) *
      (wave ψ (a*j+b*k+x*i) - wave ψ (a*k+b*j+x*i)) := by
  simp only [Five.atom,Five.wedge,sub_mul,mul_sub,← join hp]
  apply congrArg₂ (fun s t : ℂ => s-t) <;> apply congrArg (wave ψ) <;> ring

theorem gain_sum12 (hp : IsPrimitiveRoot ψ 7) (h c a b x i j k : I) :
    Five.gen ψ (h+a) (h+b) c (c-i) (c-j) (c-k) (h+x) * wave ψ (x*c) =
    wave ψ (h*(i+j+k-c)) * alt12 (wave ψ) a b x i j k := by
  rw [Five.gen,add_mul,add_mul,gain12 hp,gain12 hp,gain12 hp]
  rw [show j+k+i=i+j+k by ring,show k+i+j=i+j+k by ring]
  unfold alt12
  ring

theorem one_response12 (hp : IsPrimitiveRoot ψ 7) (h c a b x i j k d : I) :
    Five.gen ψ (h+a) (h+b) c (c-i) (c-j) (c-k) (h+x) *
      (wave ψ ((h+x-h)*(c+d)) - wave ψ ((h+x-h)*(c-d))) =
    wave ψ (h*(i+j+k-c)) * response12 ψ a b x i j k d := by
  have e : wave ψ ((h+x-h)*(c+d)) - wave ψ ((h+x-h)*(c-d)) =
      wave ψ (x*c)*oddWave ψ (d*x) := by
    rw [show (h+x-h)*(c+d)=x*c+d*x by ring,
      show (h+x-h)*(c-d)=x*c+ -(d*x) by ring,join hp,join hp,oddWave,mul_sub]
  rw [e,← mul_assoc,gain_sum12 hp,response12]
  ring

theorem two_response12 (hp : IsPrimitiveRoot ψ 7) (w : Wing12 Y h x y)
    (c a b i j k d : I) :
    let F := Five.gen ψ (h+a) (h+b) c (c-i) (c-j) (c-k)
    marked ψ Y h F (c+d) - marked ψ Y h F (c-d) =
    wave ψ (h*(i+j+k-c)) * (response12 ψ a b x i j k d +
      response12 ψ a b y i j k d) := by
  dsimp only
  have hx : h≠h+x := by intro e; exact w.nx (by linear_combination -e)
  have hy : h≠h+y := by intro e; exact w.ny (by linear_combination -e)
  have no : h ∉ ({h+x,h+y} : Finset I) := by simp [hx,hy]
  have off : h+x ∉ ({h+y} : Finset I) :=
    fun e => w.xy (add_left_cancel (Finset.mem_singleton.mp e))
  rw [marked_diff hp,w.keys_eq,Finset.sum_insert no,Finset.sum_insert off,
    Finset.sum_singleton,sub_self,zero_mul,zero_mul,sub_self,mul_zero,zero_add,
    one_response12 hp,one_response12 hp,mul_add]

theorem line12 (hq : IsPrimitiveRoot q 14)
    (both : X ∩ Y={h}) (dim : (X ∪ Y).card=M.card+1)
    (w : Wing12 Y h x y) (r : Axis12 M N c d)
    (v : Void12 (X ∪ Y) h a b) (u : Omit12 M c i j k) :
    Signed (-q) X Y M N ↔
    response12 (-q) a b x i j k d + response12 (-q) a b y i j k d = 0 := by
  have hp := seven_root hq
  have nn : c+d ∈ N := by rw [r.pair]; simp
  have np : c-d ∈ N := by rw [r.pair]; simp
  let F := Five.gen (-q) (h+a) (h+b) c (c-i) (c-j) (c-k)
  have long := Five.long_zero hp (u.frame v) c
  have off : marked (-q) (X ∪ Y) h F (c+d) -
      marked (-q) (X ∪ Y) h F (c-d)=0 := by
    unfold marked F
    rw [long _ (r.inside nn),long _ (r.inside np),zero_mul,zero_mul,sub_zero]
  have price : marked (-q) Y h F (c+d) - marked (-q) Y h F (c-d) =
      wave (-q) (h*(i+j+k-c)) * (response12 (-q) a b x i j k d +
        response12 (-q) a b y i j k d) :=
    two_response12 hp w c a b i j k d
  rw [lever_frame hq both (N := N) ⟨c+d,nn⟩ dim (u.frame v) c]
  change Steady (-q) (X ∪ Y) Y N h F ↔ _
  constructor
  · intro step
    have eq := steady_pair hp step nn np
    rw [off,price] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left
      (by norm_num))).resolve_left (wave_live hp _)
  · intro eq
    rw [r.pair]
    apply steady_back hp
    rw [off,price,eq,mul_zero,mul_zero]

end RF.T41.Fourteen.Rows.Six
