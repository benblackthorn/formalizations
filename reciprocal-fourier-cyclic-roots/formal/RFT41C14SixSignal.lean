module

public import RFT41C14SixOneZero

public section

/- Exact signed identity before any moment comparison. The third wedge is negative and the input
wave uses -xt. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {a b h i j k : I}

/-- Wave at a residue minus the wave at its negative. -/
@[expose] def oddWave (ψ : ℂ) (u : I) := wave ψ u - wave ψ (-u)
/-- Wave at a residue plus the wave at its negative. -/
@[expose] def pairWave (ψ : ℂ) (u : I) := wave ψ u + wave ψ (-u)

/-- Odd wave at twice the centre minus the two displaced odd waves. -/
@[expose] def signal (ψ : ℂ) (r z : I) :=
  oddWave ψ (2*z) - (oddWave ψ (z+r) + oddWave ψ (z-r))

theorem oddWave_twice (hp : IsPrimitiveRoot ψ 7) (z : I) :
    oddWave ψ (2*z) = oddWave ψ z * pairWave ψ z := by
  unfold oddWave pairWave
  rw [show -(2*z) = -z + -z by ring,two_mul,join hp,join hp]
  ring

theorem oddWave_both (hp : IsPrimitiveRoot ψ 7) (z r : I) :
    oddWave ψ (z+r) + oddWave ψ (z-r) = oddWave ψ z * pairWave ψ r := by
  unfold oddWave pairWave
  rw [show -(z+r) = -z + -r by ring,show -(z-r) = -z + r by ring,
    show z-r = z + -r by ring]
  simp only [join hp]
  ring

theorem source_factor (hp : IsPrimitiveRoot ψ 7)
    (s : a+b=2*h) (t : i+j=2*k) (x : I) :
    Five.gen ψ a b k i j k x =
      oddWave ψ ((a-h)*(i-k)) * wave ψ (-(x*k)) *
        (pairWave ψ ((x-h)*(i-k)) - pairWave ψ ((a-h)*(i-k))) := by
  have hb : b=h-(a-h) := by linear_combination s
  have hj : j=k-(i-k) := by linear_combination t
  let r := (a-h)*(i-k)
  let z := (x-h)*(i-k)
  have p : Five.wedge ψ a b (k-j) (k-k) * wave ψ (-(x*i)) =
      oddWave ψ r * wave ψ (-(x*k)) * wave ψ (-z) := by
    rw [hb,hj]
    simp only [Five.wedge,oddWave,sub_mul,← join hp]
    unfold r z
    apply congrArg₂ (fun u v : ℂ => u-v) <;> apply congrArg (wave ψ) <;> ring
  have m : Five.wedge ψ a b (k-k) (k-i) * wave ψ (-(x*j)) =
      oddWave ψ r * wave ψ (-(x*k)) * wave ψ z := by
    rw [hb,hj]
    simp only [Five.wedge,oddWave,sub_mul,← join hp]
    unfold r z
    apply congrArg₂ (fun u v : ℂ => u-v) <;> apply congrArg (wave ψ) <;> ring
  have n : Five.wedge ψ a b (k-i) (k-j) = -oddWave ψ (2*r) := by
    rw [hb,hj,Five.wedge,oddWave,neg_sub]
    unfold r
    apply congrArg₂ (fun u v : ℂ => u-v) <;> apply congrArg (wave ψ) <;> ring
  unfold Five.gen Five.atom
  rw [p,m,n,oddWave_twice hp]
  unfold pairWave r z
  ring

theorem signal_at (hp : IsPrimitiveRoot ψ 7)
    (s : a+b=2*h) (t : i+j=2*k) (x : I) :
    Five.gen ψ a b k i j k x *
      (wave ψ ((x-h)*i) - wave ψ ((x-h)*j)) =
      oddWave ψ ((a-h)*(i-k)) * wave ψ (-(h*k)) *
        signal ψ ((a-h)*(i-k)) ((x-h)*(i-k)) := by
  have hj : j=k-(i-k) := by linear_combination t
  have dif : wave ψ ((x-h)*i) - wave ψ ((x-h)*j) =
      wave ψ ((x-h)*k) * oddWave ψ ((x-h)*(i-k)) := by
    rw [hj,oddWave,mul_sub (wave ψ ((x-h)*k)),← join hp,← join hp]
    apply congrArg₂ (fun u v : ℂ => u-v) <;> apply congrArg (wave ψ) <;> ring
  have cancel : wave ψ (-(x*k)) * wave ψ ((x-h)*k) = wave ψ (-(h*k)) := by
    rw [← join hp]
    apply congrArg (wave ψ)
    ring
  rw [source_factor hp s t x,dif,signal,oddWave_twice hp,oddWave_both hp,← cancel]
  ring

end RF.T41.Fourteen.Rows.Six
