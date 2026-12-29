module

public import RFT31WindowStatement
public import RFT31SlotQuartic
public import RFT31CircleStagger
import RFT31CircleLinear

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

open CongruenceTorus

variable {V : Chart 26} {m : ℕ} {t : ℂ}

variable {f : ℂ → ℂ} {c v : ℂ}

theorem thirteen (h : checkedLevel f c) :
    ∃ ξ : ℂ, ξ ≠ 0 ∧ f ξ ≠ c := by
  have hp := Complex.isPrimitiveRoot_exp 13 (by decide)
  exact ⟨_, hp.ne_zero (by decide), h _ (.inl ((hp.pow_eq_one_iff_dvd 234).mpr (by decide)))
    (hp.pow_ne_one_of_pos_of_lt (by decide) (by decide))⟩

theorem bandAmount (hv : narrow 0 2 V) (ω : ℂ) (S : Finset (ZMod 26)) :
    band 5 2 (amount V ω S) :=
  total S (fun k z => profile ω (atPhase V z) k)
    (fun k => value_band (by decide) hv ω k)

theorem quarticBound (hf : band 5 2 f) (h : checkedLevel f c)
    (ht : t ≠ 0) (hv : IsPrimitiveRoot v m) (hm : 0 < m)
    (J : Finset ℕ) (hj : ∀ j ∈ J, j < m)
    (he : ∀ j ∈ J, f (t*v^j) = c) : J.card ≤ 4 := by
  classical
  obtain ⟨ξ,hξ,hc⟩ := thirteen h
  obtain ⟨P,hp,hd,hvP⟩ := Finite29.AnchorSlot.quartic hf hξ hc
  let g : ℕ → ℂ := fun j => t * v ^ j
  have hi : Set.InjOn g (↑J : Set ℕ) := by
    intro i hin j hjn hij
    exact hv.pow_inj (hj i hin) (hj j hjn) (mul_left_cancel₀ ht hij)
  have hr : J.image g ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hz
    have hn : g j ≠ 0 := mul_ne_zero ht (pow_ne_zero _ (hv.ne_zero hm.ne'))
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    change P.eval (g j) = 0
    rw [hvP _ hn, show f (g j) = c from he j hj', sub_self, mul_zero]
  calc
    J.card = (J.image g).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hr
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 4 := hd

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow
