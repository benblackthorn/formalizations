module

public import RFT31FifthConstant
import RFT31MotionTurn

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {F G : Presentation} {z a : ℂ} {r : Bool}

theorem broad_iff (hz : IsPrimitiveRoot z 5) (hF : short F) (hG : short G) :
    (∃ (u : ℂ) (v : Bool), rotating F G u v) ↔ oneRead z F G := by
  constructor
  · rintro ⟨u,v,h⟩
    have hu := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide)
    rcases normalized hz hF hG h with ⟨ha,g,hg⟩ | ⟨hs,hs',g,hg⟩
    · exact ⟨⟨u,ha,v⟩,g,hg z hu⟩
    let p : Turn := ⟨1,one_pow _,false⟩
    exact ⟨p,g,by rw [hs _ (turnNorm p hu), hs' z hu, hg]⟩
  · rintro ⟨p,g,hg⟩
    exact ⟨p.a,p.reflect,Complex.norm_eq_one_of_pow_eq_one p.twelfth (by decide),
      fun t ht => ⟨g,(readFrame hz hF hG p g).mp hg t ht⟩⟩

/-- Five is enough because each signed time difference lies between −2 and 2.
No all-parameter frame consistency is required in the original comparison. -/
theorem comparison (hz : IsPrimitiveRoot z 5) (hF : short F) (hG : short G) :
    ((∃ (u : ℂ) (v : Bool), rotating F G u v) ↔ tracked F G) ∧
    (tracked F G ↔ oneRead z F G) ∧
    (oneRead z F G ↔ ∃ p g, fixed F G p g) := by
  have e := read_iff hz hF hG
  refine ⟨(broad_iff hz hF hG).trans e,e.symm,?_⟩
  exact ⟨fun ⟨p,g,h⟩ => ⟨p,g,(readFrame hz hF hG p g).mp h⟩,
    fun ⟨p,g,h⟩ => ⟨p,g,(readFrame hz hF hG p g).mpr h⟩⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
