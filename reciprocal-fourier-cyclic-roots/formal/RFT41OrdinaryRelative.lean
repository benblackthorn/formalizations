module

public import RFT41OrdinarySupport
public import RFT41OrdinaryExcise

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

variable (D : ShortComplex (QComplex.{u})) (hD : D.ShortExact)

/-- Chains whose boundary lies in the image can be moved into it by a boundary. -/
abbrev Fills {K L : QComplex.{u}} (f : K ⟶ L) : Prop :=
  ∀ (n : ℕ) (x : L.X n),
    (L.d n (n - 1)).hom x ∈ LinearMap.range (f.f (n - 1)).hom →
      ∃ v : L.X (n + 1), x + (L.d (n + 1) n).hom v ∈ LinearMap.range (f.f n).hom

theorem down_next (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n with
  | zero => exact ChainComplex.next_nat_zero
  | succ m => exact ChainComplex.next_nat_succ m

theorem up_exact (K : QComplex.{u}) (n : ℕ) :
    K.ExactAt n ↔ ∀ x : K.X n, (K.d n (n - 1)).hom x = 0 →
      ∃ v : K.X (n + 1), (K.d (n + 1) n).hom v = x := by
  rw [exactAt_iff' K (n + 1) n (n - 1) (ChainComplex.prev ℕ n) (down_next n),
    ShortComplex.moduleCat_exact_iff]; rfl

theorem map_boundary {K L : QComplex.{u}} (f : K ⟶ L) (i j : ℕ) (v : K.X i) :
    (L.d i j).hom ((f.f i).hom v) = (f.f j).hom ((K.d i j).hom v) :=
  congrArg (fun a : K.X i ⟶ L.X j => a.hom v) (f.comm i j)

include hD in
theorem range_relative (n : ℕ) (x : D.X₂.X n) :
    x ∈ LinearMap.range (D.f.f n).hom ↔ (D.g.f n).hom x = 0 := by
  have h : LinearMap.range (D.f.f n).hom = LinearMap.ker (D.g.f n).hom :=
    ((shortExact_iff_degreewise_shortExact D).mp hD n).exact.moduleCat_range_eq_ker
  rw [h, LinearMap.mem_ker]

include hD in
theorem quotient_exact (h : Fills D.f) (n : ℕ) : D.X₃.ExactAt n := by
  rw [up_exact]
  intro z hz
  have hs : Function.Surjective (D.g.f n).hom :=
    ((shortExact_iff_degreewise_shortExact D).mp hD n).moduleCat_surjective_g
  obtain ⟨x, rfl⟩ := hs z
  rw [map_boundary] at hz
  obtain ⟨v, hv⟩ := h n x ((range_relative D hD _ _).mpr hz)
  rw [range_relative D hD, map_add] at hv
  refine ⟨-((D.g.f (n + 1)).hom v), ?_⟩
  rw [map_neg, map_boundary]
  exact (eq_neg_iff_add_eq_zero.mpr hv).symm

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
