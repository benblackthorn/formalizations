module

public import Order25GapPairBasicMoment
public import Order25SpectrumInterpolate
import Order25LinesMoments

/-! Detect when a sparse difference is a strip by its moments. -/

public section
noncomputable section
open scoped BigOperators
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General.UniformCase (moment)
open LegendrePairs.Order25.FifthCensus.ProfileData (plain strip)
open LegendrePairs.Order25.Lines (five_sum)

private theorem rect_sep {I J R : Type*} [CommSemiring R]
    (S : Finset I) (K : Finset J) (a : I → R) (b : J → R) :
    (∑ k ∈ K, ∑ s ∈ S, a s * b k) =
      (∑ s ∈ S, a s) * (∑ k ∈ K, b k) := by
  calc
    _ = ∑ k ∈ K, (∑ s ∈ S, a s) * b k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
    _ = _ := by rw [Finset.mul_sum]

private theorem weighted_gauge_zero {I J R : Type*} [Fintype I] [Fintype J]
    [CommSemiring R] (x : I → R) (y : J → R) (p : I → R) (q : J → R)
    (f j : I → R) (g h : J → R)
    (hx : (∑ s, x s) = 0) (hy : (∑ k, y k) = 0)
    (hp : (∑ s, x s * p s) = 0) (hq : (∑ k, y k * q k) = 0) :
    (∑ k, ∑ s, (f s + g k + q k * j s + p s * h k) * (x s * y k)) = 0 := by
  calc
    _ = ∑ k, ∑ s, ((f s * x s) * y k + x s * (g k * y k) +
          (j s * x s) * (y k * q k) + (x s * p s) * (h k * y k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [rect_sep Finset.univ Finset.univ (fun s => f s * x s) y,
          rect_sep Finset.univ Finset.univ x (fun k => g k * y k),
          rect_sep Finset.univ Finset.univ (fun s => j s * x s) (fun k => y k * q k),
          rect_sep Finset.univ Finset.univ (fun s => x s * p s) (fun k => h k * y k),
          hx, hy, hp, hq]
      simp

theorem strip_plain_moments {T U : PhaseTable}
    (hTU : strip plain (axes T) (axes U)) :
    moment U (fun s k => s^2*k^2) = moment T (fun s k => s^2*k^2) ∧
    moment U (fun s k => s*k^2) = moment T (fun s k => s*k^2) ∧
    moment U (fun s k => s^2*k) = moment T (fun s k => s^2*k) := by
  obtain ⟨f,g,j,h,he⟩ := hTU
  have he' (s k : F) : U (s,k) = T (s,k) + (f s + g k + k*j s + s*h k) := by
    simpa only [axes,plain,Equiv.refl_apply] using he s k
  have lift (x y : F → F) (hx : (∑ s, x s) = 0) (hy : (∑ k, y k) = 0)
      (hp : (∑ s, x s*s) = 0) (hq : (∑ k, y k*k) = 0) :
      moment U (fun s k => x s*y k) = moment T (fun s k => x s*y k) := by
    change (∑ k : F, ∑ s : F, U (s,k)*(x s*y k)) =
      (∑ k : F, ∑ s : F, T (s,k)*(x s*y k))
    calc
      _ = ∑ k : F, ∑ s : F, (T (s,k)*(x s*y k) +
          (f s + g k + k*j s + s*h k)*(x s*y k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [he', add_mul]
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        have hw := weighted_gauge_zero x y id id f j g h hx hy hp hq
        simp only [id_eq] at hw
        rw [hw, add_zero]
  have smallPow1 : (∑ t : F, t) = 0 := by rw [LegendrePairs.Order25.Lines.five_sum]; decide
  have smallPow2 : (∑ t : F, t^2) = 0 := by rw [LegendrePairs.Order25.Lines.five_sum]; decide
  have smallPow3 : (∑ t : F, t^3) = 0 := by rw [LegendrePairs.Order25.Lines.five_sum]; decide
  have d2 : (∑ t : F, t*t) = 0 := by simpa only [pow_two] using smallPow2
  have d3 : (∑ t : F, t^2*t) = 0 := by simpa only [pow_succ _ 2] using smallPow3
  exact ⟨lift (fun t => t^2) (fun t => t^2) smallPow2 smallPow2 d3 d3,
    lift id (fun t => t^2) smallPow1 smallPow2 d2 d3,
    lift (fun t => t^2) id smallPow2 smallPow1 d3 d2⟩

private theorem sparse_weighted (a b c : F) (x y : F → F) :
    moment (sparse a b c) (fun s k => x s*y k) =
      a * (∑ s : F, s^2*x s) * (∑ k : F, k^2*y k) +
      b * (∑ s : F, s^3*x s) * (∑ k : F, k^2*y k) +
      c * (∑ s : F, s^2*x s) * (∑ k : F, k^3*y k) := by
  have pull (d : F) (z : F → F) : (∑ s : F, d*z s) = d*(∑ s : F, z s) := by
    rw [Finset.mul_sum]
  change (∑ k : F, ∑ s : F, (a*s^2*k^2 + b*s^3*k^2 + c*s^2*k^3)*(x s*y k)) = _
  calc
    _ = ∑ k : F, ∑ s : F, ((a*(s^2*x s))*(k^2*y k) +
        (b*(s^3*x s))*(k^2*y k) + (c*(s^2*x s))*(k^3*y k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [rect_sep Finset.univ Finset.univ (fun s => a*(s^2*x s)) (fun k => k^2*y k),
          rect_sep Finset.univ Finset.univ (fun s => b*(s^3*x s)) (fun k => k^2*y k),
          rect_sep Finset.univ Finset.univ (fun s => c*(s^2*x s)) (fun k => k^3*y k),
          pull a, pull b, pull c]

theorem sparse_moments (a b c : F) :
    moment (sparse a b c) (fun s k => s^2*k^2) = a ∧
    moment (sparse a b c) (fun s k => s*k^2) = b ∧
    moment (sparse a b c) (fun s k => s^2*k) = c := by
  have p22 : (∑ t : F, t^2*t^2) = -1 := by rw [LegendrePairs.Order25.Lines.five_sum]; decide
  have p32 : (∑ t : F, t^3*t^2) = 0 := by rw [LegendrePairs.Order25.Lines.five_sum]; decide
  have p21 : (∑ t : F, t^2*t) = 0 := by rw [LegendrePairs.Order25.Lines.five_sum]; decide
  have p31 : (∑ t : F, t^3*t) = -1 := by rw [LegendrePairs.Order25.Lines.five_sum]; decide
  refine ⟨?_, ?_, ?_⟩
  · rw [sparse_weighted a b c (fun t => t^2) (fun t => t^2), p22, p32]; ring
  · have e := sparse_weighted a b c id (fun t => t^2)
    dsimp only [id] at e
    rw [p21,p31,p22,p32] at e
    calc
      _ = _ := e
      _ = _ := by ring
  · have e := sparse_weighted a b c (fun t => t^2) id
    dsimp only [id] at e
    rw [p22,p21,p32,p31] at e
    calc
      _ = _ := e
      _ = _ := by ring

theorem strip_sparse_iff (a b c a' b' c' : F) :
    strip plain (axes (sparse a b c)) (axes (sparse a' b' c')) ↔
      a=a' ∧ b=b' ∧ c=c' := by
  constructor
  · intro h
    obtain ⟨m22,m12,m21⟩ := strip_plain_moments h
    obtain ⟨r22,r12,r21⟩ := sparse_moments a b c
    obtain ⟨s22,s12,s21⟩ := sparse_moments a' b' c'
    exact ⟨r22.symm.trans (m22.symm.trans s22),
      r12.symm.trans (m12.symm.trans s12), r21.symm.trans (m21.symm.trans s21)⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun s k => by simp⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
