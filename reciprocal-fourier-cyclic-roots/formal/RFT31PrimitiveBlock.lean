module

public import RFT31PrimitiveStatement
public import RFT31GraphSupport

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

variable {P : Finset (ZMod n)}

theorem present {j : ZMod n} : j ∈ occupied v ↔ v j ≠ 0 := by
  simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and]

theorem sounded {k : ZMod n} : k ∈ tones ω v ↔ transform ω v k ≠ 0 :=
  present

theorem Excursion.entries (H : Excursion ω B x v P) (j : ZMod n) :
    v j = 0 ∨ IsOfFinOrder (v j) :=
  (H.letters j).imp_right (fun (h : v j = x j) => h.symm ▸ H.original j)

theorem Excursion.other (H : Excursion ω B x v P) (j : ZMod n) :
    (x-v) j = 0 ∨ IsOfFinOrder ((x-v) j) := by
  rw [Pi.sub_apply]
  rcases H.letters j with he|he
  · rw [he,sub_zero]
    exact Or.inr (H.original j)
  rw [he,sub_self]
  exact Or.inl rfl

theorem Excursion.actual (H : Excursion ω B x v P) (hω : IsPrimitiveRoot ω n)
    (k : ZMod n) (hk : k ∈ tones ω v) : energy ω v k = profile ω B k := by
  rw [← H.spectrum, profile_eq hω H.original]
  unfold energy
  rw [H.reading k hk]

theorem core_support (hω : IsPrimitiveRoot ω n) (hk : ω ∈ K)
    (hw : ∀ k, profile ω B k ∈ K) (h : core K ω B P)
    (hu : ∀ j, v j = 0 ∨ IsOfFinOrder (v j))
    (he : ∀ k, transform ω v k ≠ 0 → energy ω v k = profile ω B k)
    (hz : transform ω v 0 = 0) : tones ω v ⊆ P := by
  have hpath {k l : ZMod n} (hp : Relation.EqvGen (edge K (profile ω B)) k l) :
      transform ω v k ≠ 0 ↔ transform ω v l ≠ 0 := by
    induction hp with
    | rel _ _ hkl => exact edge_support hω hk hw hu he hkl
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  intro k hc
  by_contra hm
  exact (hpath (h k hm)).mpr (sounded.mp hc) hz

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
