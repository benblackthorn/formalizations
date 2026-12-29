module

public import RFT31FifthScalar
import RFT31MotionTurn

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {F G : Presentation} {z : ℂ}

theorem entry (hF : short F) (b : Bool) (i : Time) :
    monomial 6 (fun t => F t b i) := by
  obtain ⟨c,e,hc,hl,hr,h⟩ := hF.2 b i 0
  refine ⟨c,e,hc,hl,hr,fun t ht => ?_⟩
  simpa only [hF.1 t ht b, div_one] using h t ht

theorem viewed (hF : short F) (g : Frame) (b : Bool) (j : Time) :
    monomial 6 (fun t => view g (F t) b j) := by
  unfold view sample
  cases hg : g.rev b
  · simpa only [Bool.false_eq_true, ite_false] using
      hF.2 (toggle g.swap b) (g.shift b + (g.time : Time) * j) (g.shift b)
  · simpa only [ite_true] using
      hF.2 (toggle g.swap b) (g.shift b) (g.shift b - (g.time : Time) * j)

theorem raised {f : ℂ → ℂ} (h : monomial 6 f) : monomial 12 f := by
  obtain ⟨c,e,hc,hl,hr,hf⟩ := h
  exact ⟨c,e,twice hc,hl,hr,hf⟩

/-- Reflection negates the signed difference; it does not conjugate the
factor p.a that multiplies the inverted parameter. -/
theorem turned {f : ℂ → ℂ} (h : monomial 6 f) (p : Turn) :
    monomial 12 (fun t => f (turn p t)) := by
  obtain ⟨c,e,hc,hl,hr,hf⟩ := h
  have hd : (c * p.a ^ e) ^ 12 = 1 := by
    have hc' : c ^ 12 = 1 := twice hc
    rw [mul_pow, hc', one_mul, flipped, p.twelfth, one_zpow]
  refine ⟨c * p.a ^ e,if p.reflect then -e else e,hd,?_,?_,?_⟩
  · split <;> omega
  · split <;> omega
  intro t ht
  change f (turn p t) = _
  rw [hf _ (turnNorm p ht), turn, mul_zpow, ← mul_assoc]
  cases hp : p.reflect <;> simp only [Bool.false_eq_true, ite_false, ite_true, inv_zpow']

/-- The one sample fixes every coordinate of each shore in the named frame. -/
theorem readFrame (hz : IsPrimitiveRoot z 5) (hF : short F) (hG : short G)
    (p : Turn) (g : Frame) :
    G z = view g (F (turn p z)) ↔ fixed F G p g := by
  constructor
  · intro h t ht
    funext b j
    exact readScalar hz (raised (entry hG b j)) (turned (viewed hF g b j) p)
      (congrFun (congrFun h b) j) t ht
  · intro h
    exact h z (Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide))

theorem read_iff (hz : IsPrimitiveRoot z 5) (hF : short F) (hG : short G) :
    oneRead z F G ↔ tracked F G := by
  constructor
  · rintro ⟨p,g,h⟩
    exact ⟨p,fun t ht => ⟨g,(readFrame hz hF hG p g).mp h t ht⟩⟩
  · rintro ⟨p,h⟩
    exact ⟨p,h z (Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide))⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
