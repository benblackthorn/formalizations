module

public import RFT31PrimitiveBlock
public import RFT31TurnAlias
public import RFT31TernaryAttach

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

variable {P : Finset (ZMod n)}

theorem active_missing (hω : IsPrimitiveRoot ω n) (hx : torsion x)
    (b : ZMod n → ℤ) (hb : vanishing x b) (h0 : b 0 = 0)
    {j : ZMod n} (hj : b j ≠ 0) :
    ∃ i : ZMod n, transform ω (sparse x b (b i)) 0 = 0 := by
  by_cases h : transform ω (sparse x b (b 0)) 0 = 0
  · exact ⟨0,h⟩
  refine ⟨j,?_⟩
  by_contra h'
  rw [block_read] at h h'
  exact hj ((one_level hω hx hb 0 h' h).trans h0)

theorem eliminate (D : Model K ω B) (hω : IsPrimitiveRoot ω n) (hb : fixedOrder B 3)
    (hp : core K ω B P) (hs : stable ω B P) : rigid ω B := by
  intro x hx ht b h0 hv j
  by_contra hj
  obtain ⟨i,hi⟩ := active_missing hω hx b hv h0 hj
  apply hs x (sparse x b (b i))
  refine ⟨hx,ht,?_,⟨i,present.mpr ?_⟩,?_,?_⟩
  · intro l
    by_cases hl : b l = b i
    · exact Or.inr (ite_eq_left hl)
    exact Or.inl (ite_eq_right hl)
  · rw [sparse,ite_eq_left rfl]
    exact torsion_ne (hx i)
  · refine core_support hω D.base (D.membership hω hb) hp (sparse_torsion hx b (b i)) ?_ hi
    rw [← ht]
    exact active_weights hω hx hv (b i)
  · exact fun k hk => active_read hω hx hv (b i) k (sounded.mp hk)

theorem at_of_stable (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (ha : fixedOrder A 3) (hb : fixedOrder B 3) (hm : mating A B)
    (hp : core K ω B P) (hs : stable ω B P) : controlled (mateFibre A) 0 3 :=
  from_rigid hω ha hb hm (eliminate D hω hb hp hs)

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
