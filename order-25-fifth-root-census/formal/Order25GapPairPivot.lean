module

public import Order25GapPairSamples

public section

/- One row restriction in the original 25 by 25 coordinates. A pivot
   chosen over the rationals eliminates the very same coordinate over
   the complex numbers. Zero pivot rows consume no coordinate. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Sampling

variable {K : Type} [Field K] {S T : Submodule K (Mat K)}
variable {J : Finset Cell}

theorem initial (h : ∀ X : Mat K, X ∈ S) : Exact S Finset.univ := by
  constructor
  · intro X _ hz
    apply Matrix.ext
    intro i j
    exact hz (i,j) (Finset.mem_univ _)
  · intro p _
    refine ⟨Matrix.of (fun i j => if (i,j)=p then (1:K) else 0),h _,?_⟩
    intro q _
    rfl

theorem restrict (h : Exact S J) (M : Mat K →ₗ[K] K)
    (cutRow : ∀ X, X ∈ T ↔ X ∈ S ∧ M X = 0)
    {p : Cell} {D : Mat K} (hd : D ∈ S)
    (hdp : hit J p D) (hn : M D ≠ 0) : Exact T (J.erase p) := by
  constructor
  · intro X hx hz
    obtain ⟨hxS,hxM⟩ := (cutRow X).mp hx
    have line : X = read X p • D := by
      apply sub_eq_zero.mp
      apply h.zero _ (S.sub_mem hxS (S.smul_mem _ hd))
      intro q hq
      change read X q - read X p * read D q = 0
      rw [hdp q hq]
      by_cases e : q=p
      · rw [ite_eq_left e,e,mul_one,sub_self]
      · rw [ite_eq_right e,hz q (Finset.mem_erase.mpr ⟨e,hq⟩),mul_zero,sub_zero]
    have hpZero : read X p = 0 := by
      have eq : M (read X p • D) = 0 := (congrArg M line.symm).trans hxM
      rw [map_smul,smul_eq_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right hn
    exact line.trans (by rw [hpZero,zero_smul])
  · intro q hq
    obtain ⟨Y,hy,hyq⟩ := h.fill q (Finset.mem_erase.mp hq).2
    refine ⟨Y - (M Y / M D) • D,(cutRow _).mpr ⟨S.sub_mem hy (S.smul_mem _ hd),?_⟩,?_⟩
    · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
    · intro r hr
      obtain ⟨ne,hrJ⟩ := Finset.mem_erase.mp hr
      change read Y r - (M Y / M D) * read D r = _
      rw [hdp r hrJ,ite_eq_right ne,mul_zero,sub_zero,hyq r hrJ]

theorem shared_step {A A' : Submodule ℚ (Mat ℚ)} {B B' : Submodule ℂ V}
    (a : Exact A J) (b : Exact B J)
    (lift : ∀ X ∈ A, extend (Rat.castHom ℂ) X ∈ B)
    (M : Mat ℚ →ₗ[ℚ] ℚ) (N : V →ₗ[ℂ] ℂ)
    (comm : ∀ X, N (extend (Rat.castHom ℂ) X) = Rat.castHom ℂ (M X))
    (ac : ∀ X, X ∈ A' ↔ X ∈ A ∧ M X = 0)
    (bc : ∀ X, X ∈ B' ↔ X ∈ B ∧ N X = 0) :
    ∃ J' : Finset Cell, Exact A' J' ∧ Exact B' J' := by
  by_cases yes : ∃ p ∈ J, ∃ D ∈ A, hit J p D ∧ M D ≠ 0
  · obtain ⟨p,_,D,hd,hpd,hn⟩ := yes
    have nz : N (extend (Rat.castHom ℂ) D) ≠ 0 := by
      intro z
      rw [comm] at z
      exact hn ((Rat.castHom ℂ).injective (z.trans (map_zero (Rat.castHom ℂ)).symm))
    exact ⟨J.erase p, restrict a M ac hd hpd hn,
      restrict b N bc (lift D hd) (transfer hpd) nz⟩
  · have van (p : Cell) (hp : p ∈ J) (D : Mat ℚ) (hd : D ∈ A) (hpd : hit J p D) :
        M D = 0 := by
      by_contra hn
      exact yes ⟨p,hp,D,hd,hpd,hn⟩
    refine ⟨J,⟨fun X hx => a.zero X ((ac X).mp hx).1,?_⟩,
      ⟨fun X hx => b.zero X ((bc X).mp hx).1,?_⟩⟩
    · intro p hp
      obtain ⟨D,hd,hpd⟩ := a.fill p hp
      exact ⟨D,(ac D).mpr ⟨hd,van p hp D hd hpd⟩,hpd⟩
    · intro p hp
      obtain ⟨D,hd,hpd⟩ := a.fill p hp
      refine ⟨extend (Rat.castHom ℂ) D,(bc _).mpr ⟨lift D hd,?_⟩,transfer hpd⟩
      rw [comm,van p hp D hd hpd,map_zero]

end LegendrePairs.Order25.FifthCensus.GapPair.Sampling
end
