module

public import Order25SpectrumLocalTriangles
import Mathlib.Algebra.Field.ZMod

public section

/- Joint fixed equations on the original labels. The two triangles are
   necessary; on the permitted lines the toll itself vanishes, giving sufficiency. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket
open GapPair renaming run → line

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open LegendrePairs.Order25.Lines (tone tone_zero)
open General (basic startRay toll)
open General.UniformCase (pt pt_zero)

/-- Sites allowed in a joint solution, including the additional opposite pairs for the last row. -/
@[expose]
def openAt (n : Fin 6) (a p : Axis) : Prop :=
  p.1=0 ∨ p.2=0 ∨ n=0 ∨ (n=5 ∧ a.1+a.2=0 ∧ p.1+p.2=0)

/-- The modes are constant along the prescribed lines and vanish off the allowed sites. -/
@[expose]
def still (n : Fin 6) (x : Modes) : Prop :=
  (∀ a p i, x a p = x (pt a p i) p) ∧ ∀ a p, x a p ≠ 0 → openAt n a p

theorem tests : ∀ (n : Fin 6) (a c : F), c ≠ 0 →
    (slot n).1 + 3*a*(slot n).2.2=0 → (slot n).2.1 + c*(slot n).2.2=0 →
    n=0 ∨ (n=5 ∧ a=0 ∧ c= -1) := by decide

theorem support {n : Fin 6} {x : Modes} (h : together (datum n) x)
    (a p : Axis) (hn : x a p ≠ 0) : openAt n a p := by
  rcases a with ⟨s,k⟩
  rcases p with ⟨p,r⟩
  by_cases hp : p=0
  · exact Or.inl hp
  by_cases hr : r=0
  · exact Or.inr (Or.inl hr)
  let c := r/p
  have hc : c ≠ 0 := div_ne_zero hr hp
  have prod : p*c=r := by rw [mul_comm,div_mul_cancel₀ _ hp]
  have start : x (line (s-k*c) c k) (p,p*c) ≠ 0 := by
    simpa only [line,sub_add_cancel,prod] using hn
  obtain ⟨d,e⟩ := two_tests (z:=slot n) h hp (s-k*c) c k hc start
  refine Or.inr (Or.inr ?_)
  rcases tests n _ _ hc d e with eq | ⟨eq,h₁,h₂⟩
  · exact Or.inl eq
  · refine Or.inr ⟨eq,?_,?_⟩
    · change s+k=0
      rw [sub_eq_zero.mp h₁,h₂]
      ring
    · change p+r=0
      rw [← prod,h₂]
      ring

theorem opposite {x y : F} (h : x+y=0) : x= -y := by
  calc
    x = (x+y)-y := (add_sub_cancel_right _ _).symm
    _ = -y := by rw [h,zero_sub]

theorem zero_toll {n : Fin 6} {a p : Axis} (h : openAt n a p) (i : F) :
    toll (datum n) a (pt a p i) = 0 := by
  rcases h with h | h | h | ⟨h,ha,hp⟩
  · simp [toll,pt,h]
  · simp [toll,pt,h]
  · subst n
    change toll (sparse 0 0 0) a (pt a p i) = 0
    simp [toll,sparse]
  · subst n
    change toll (sparse 0 1 1) a (pt a p i) = 0
    simp only [toll,pt,sparse,opposite ha,opposite hp]
    ring

theorem walk {i : F} (hi : i ≠ 0) (a p : Axis) :
    multiply i⁻¹ (startRay basic a (pt a p i)) = p := by
  change (i⁻¹*(a.2+i*p.1-a.2),i⁻¹*(a.1+i*p.2-a.1))=p
  have remove (x y : F) : x+y-x=y := by ring
  simp only [remove,← mul_assoc,inv_mul_cancel₀ hi,one_mul]

theorem back {u : F} (hu : u ≠ 0) (a c : Axis) :
    pt a (multiply u (startRay basic a c)) u⁻¹ = c := by
  change (a.1+u⁻¹*(u*(c.1-a.1)),a.2+u⁻¹*(u*(c.2-a.2)))=c
  have cancel (x y : F) : x+(y-x)=y := by ring
  simp only [← mul_assoc,inv_mul_cancel₀ hu,one_mul,cancel]

theorem stationary (n : Fin 6) (x : Modes) :
    together (datum n) x ↔ still n x := by
  constructor
  · intro h
    refine ⟨?_,support h⟩
    intro a p i
    by_cases hi : i=0
    · rw [hi,pt_zero]
    have e := h i⁻¹ (inv_ne_zero hi) a (pt a p i)
    rw [walk hi] at e
    by_cases hz : x a p=0
    · exact hz.trans ((mul_eq_zero.mp (e.symm.trans hz)).resolve_left
        (Strips.phase_nz _)).symm
    · simpa only [zero_toll (support h a p hz) i,mul_zero,neg_zero,tone_zero,one_mul] using e
  · rintro ⟨same,valid⟩ u hu a c
    let p := multiply u (startRay basic a c)
    have e := same a p u⁻¹
    have stop : pt a p u⁻¹ = c := back hu a c
    rw [stop] at e
    change x a p = tone (-(u*toll (datum n) a c)) * x c p
    by_cases hz : x a p=0
    · rw [← e,hz,mul_zero]
    · have z := zero_toll (valid a p hz) u⁻¹
      rw [stop] at z
      rw [z,mul_zero,neg_zero,tone_zero,one_mul,e]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket
end
