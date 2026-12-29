module

public import Order25GapPairBasicDiagonal
import Order25LinesMoments
import Order25LinesEntries
import Order25GapPairOrdinaryAngular
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/- All five ordered factors are retained. The paired nontrivial root sums have
   both sum and product equal to −1. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_add tone_zero orth)
open Polynomial (X C)

/-- Complex polynomials used to express the characteristic factors of the angular operator. -/
abbrev Poly := Polynomial ℂ

/-- The constant polynomial equal to the fifth root with exponent j. -/
def rootC (j : F) : Poly := C (tone j)
/-- The monic linear factor whose root has exponent j. -/
def term (j : F) : Poly := X - rootC j
/-- The factor z⁵−1 contributed by a five-cycle of total gain zero. -/
def period : Poly := X^5-1

theorem mul_root (i j : F) : rootC i * rootC j = rootC (i+j) := by
  rw [rootC,rootC,rootC,tone_add,map_mul]

theorem root_zero : rootC 0 = 1 := by rw [rootC,tone_zero,map_one]

theorem others : rootC 1 + rootC 4 + (rootC 2 + rootC 3) = -1 := by
  have van : (∑ i : F, tone i)=0 := by
    simpa only [one_mul] using orth 1 (one_ne_zero : (1:F) ≠ 0)
  have zero : (∑ i : F, rootC i) = 0 := by
    change (∑ i : F, C (tone i)) = (0 : Poly)
    rw [← map_sum,van,map_zero]
  rw [LegendrePairs.Order25.Lines.five_sum,root_zero] at zero
  calc
    _ = 1+(rootC 1+(rootC 2+(rootC 3+rootC 4)))-1 := by ring
    _ = -1 := by rw [zero,zero_sub]

theorem pairs : (rootC 1+rootC 4)*(rootC 2+rootC 3) = -1 := by
  rw [add_mul,mul_add,mul_add,mul_root,mul_root,mul_root,mul_root,
    show (1:F)+2=3 by decide,show (1:F)+3=4 by decide,
    show (4:F)+2=1 by decide,show (4:F)+3=2 by decide]
  exact (show rootC 3+rootC 4+(rootC 1+rootC 2) =
    rootC 1+rootC 4+(rootC 2+rootC 3) by ring).trans others

theorem twin (i j : F) (e : i+j=0) :
    term i * term j = X^2+1-(rootC i+rootC j)*X := by
  calc
    _ = X^2+rootC i*rootC j-(rootC i+rootC j)*X := by unfold term; ring
    _ = _ := by rw [mul_root,e,root_zero]

theorem five_prod (f : F → Poly) :
    (∏ i, f i) = f 0*(f 1*(f 2*(f 3*f 4))) := by
  have keys : (Finset.univ : Finset F) = {0,1,2,3,4} := by decide
  rw [keys,Finset.prod_insert (by decide : (0:F) ∉ ({1,2,3,4} : Finset F)),
    Finset.prod_insert (by decide : (1:F) ∉ ({2,3,4} : Finset F)),
    Finset.prod_insert (by decide : (2:F) ∉ ({3,4} : Finset F)),
    Finset.prod_insert (by decide : (3:F) ∉ ({4} : Finset F)),Finset.prod_singleton]

theorem product_five : (∏ i, term i) = period := by
  have singles : term 0 = X-1 := by rw [term,root_zero]
  have expand (a b : Poly) :
      (X^2+1-a*X)*(X^2+1-b*X) =
        (X^2+1)^2 - (a+b)*(X^2+1)*X + (a*b)*X^2 := by ring
  calc
    _ = term 0*((term 1*term 4)*(term 2*term 3)) := by rw [five_prod]; ring
    _ = _ := by
      rw [singles,twin 1 4 (by decide),twin 2 3 (by decide),expand,others,pairs]
      unfold period
      ring

/-- The affine reindexing x ↦ ax + b of the five exponents. -/
def affine (a b : F) (n : a ≠ 0) : Equiv.Perm F where
  toFun x := a*x+b
  invFun y := a⁻¹*(y-b)
  left_inv x := by dsimp only; rw [add_sub_cancel_right,← mul_assoc,inv_mul_cancel₀ n,one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc,mul_inv_cancel₀ n,one_mul,sub_add_cancel]

theorem traverse (a b : F) (n : a ≠ 0) : (∏ t, term (a*t+b)) = period :=
  (Equiv.prod_comp (affine a b n) term).trans product_five

theorem uniform_product (f : F → Poly) (b : Poly) (e : ∀ i, f i=b) :
    (∏ i, f i) = b^5 := by
  have c : Fintype.card F = 5 := ZMod.card _
  simp only [e,Finset.prod_const,Finset.card_univ,c]

theorem block (p : Axis) (ne : p ≠ (0,0)) :
    (∏ t : Axis, term (p.1*t.2+p.2*t.1)) = period^5 := by
  rw [Fintype.prod_prod_type]
  by_cases hp : p.1=0
  · have nz : p.2 ≠ 0 := fun e => ne (Prod.ext hp e)
    rw [Finset.prod_comm]
    apply uniform_product
    intro k
    simp only [add_comm (p.1*k)]
    exact traverse _ _ nz
  · apply uniform_product
    intro i
    exact traverse _ _ hp

theorem punctured (f : F → Poly) (b : Poly) (e : ∀ i, i≠0 → f i=b) :
    (∏ i, f i) = f 0 * b^4 := by
  rw [five_prod,e 1 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide)]
  ring

theorem spectrum : diagonal.charpoly = fourier := by
  rw [diagonal,Matrix.charpoly_diagonal,Fintype.prod_prod_type]
  let f := fun p : Axis => ∏ t : Axis, term (p.1*t.2+p.2*t.1)
  change (∏ p, f p) = _
  have zero : f (0,0) = (X-1)^25 := by
    have n : Fintype.card Axis = 25 := LegendrePairs.Order25.Lines.axis_card
    simp only [f,zero_mul,zero_add,term,root_zero,Finset.prod_const,Finset.card_univ,n]
  have face (i : F) (hi : i ≠ 0) : (∏ j, f (i,j))=(period^5)^5 := by
    apply uniform_product
    intro j
    exact block (i,j) (fun e => hi (congrArg Prod.fst e))
  have edge : (∏ j, f (0,j))=f (0,0)*(period^5)^4 := by
    apply punctured
    intro j hj
    exact block (0,j) (fun e => hj (congrArg Prod.snd e))
  rw [Fintype.prod_prod_type,punctured _ _ face,edge,zero]
  change (X-1)^25*(period^5)^4*((period^5)^5)^4 = (X-1)^25*period^120
  rw [mul_assoc,← pow_mul,← pow_mul,← pow_mul,← pow_add]

theorem fourier_at_threshold {T : PhaseTable} (e : 48 ≤ signed phase (letter basic T)) :
    (angular phase (letter basic T) 1).charpoly = fourier :=
  (diagonalized (all_bills e)).trans spectrum

theorem collapse {P : Rays} {T : PhaseTable} (high : 48 ≤ signed phase (letter P T))
    (off : (angular phase (letter P T) 1).charpoly ≠ fourier) :
    ∃ D, Compare (letter P T) (chart D) := by
  rcases high_placement high with ⟨D,m⟩|h
  · have e : 48 ≤ signed phase (letter basic D) := high.trans (compare_signed m (sound P T)).le
    exact (off ((compare_angular m 1).trans (fourier_at_threshold e))).elim
  · exact h

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase
end
