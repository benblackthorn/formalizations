module

public import BHP8OneClock

public section

/- The single outer clock is retained on the product of ordered
   physical sites. Each unit tests the same unknown vector. -/
noncomputable section

namespace Butson.EightMoment
open Butson.SheetMeasure.Moments (tensor)
open Butson.TensorScale.Literal.Bridge (letters holding mem_holding)

variable {q : ℕ} [NeZero q]

/-- Simultaneous fixed space for the selected twists on the seed word and Fourier cell. -/
def fixedSpace (h : 8 ∣ q) (r : ℕ) (S : Set (ZMod q)ˣ) :
    Submodule ℂ (Site q r → ℂ) where
  carrier := {v | ∀ u ∈ S, Matrix.toLin' (coupled h r u) v = v}
  zero_mem' _ _ := map_zero _
  add_mem' {x y} hx hy u hu := by rw [map_add,hx u hu,hy u hu]
  smul_mem' c x hx u hu := by rw [map_smul,hx u hu]

theorem mem_fixed (h : 8 ∣ q) (r : ℕ) (S : Set (ZMod q)ˣ) (v : Site q r → ℂ) :
    v ∈ fixedSpace h r S ↔ ∀ u ∈ S, (coupled h r u).mulVec v = v := Iff.rfl

/-- Identify a one-site word with its only letter. -/
@[expose] def lastOnly (I : Type) : (Fin 1 → I) ≃ I where
  toFun w := w 0
  invFun a := fun _ => a
  left_inv w := funext fun i => congrArg w (Subsingleton.elim 0 i)
  right_inv _ := rfl

theorem singleton_entry {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ)
  (x y : Fin 1 → I) :
    tensor 1 M x y = M (x 0) (y 0) := by
  change (∏ i : Fin 1, M (x i) (y i)) = M (x 0) (y 0)
  trans ∏ _i : Fin 1, M (x 0) (y 0)
  · apply Finset.prod_congr rfl
    intro i _
    rw [Subsingleton.elim i 0]
  · rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one]

/-- A one-site word whose letter is a physical row and column of the inflated power. -/
abbrev SingleSite (q r : ℕ) := Fin 1 → Extended q r × Extended q r

/-- Convert a physical one-site word into a seed-cell word and a Fourier cell. -/
def siteIndex (q r : ℕ) : SingleSite q r ≃ Site q r :=
  (lastOnly _).trans (packSites q r)

theorem evaluate (h : 8 ∣ q) (r : ℕ) (u : (ZMod q)ˣ)
    (v : Site q r → ℂ) (x : SingleSite q r) :
    (tensor 1 (letters q (clock q r) u)).mulVec (v ∘ siteIndex q r) x =
      (coupled h r u).mulVec v (siteIndex q r x) := by
  change (∑ y : SingleSite q r, tensor 1 (letters q (clock q r) u) x y *
    v (siteIndex q r y)) = ∑ z : Site q r, coupled h r u (siteIndex q r x) z * v z
  simp only [singleton_entry,ordered h]
  exact Equiv.sum_comp (siteIndex q r)
    (fun z => coupled h r u (siteIndex q r x) z * v z)

theorem fixed_iff (h : 8 ∣ q) (r : ℕ) (S : Set (ZMod q)ˣ) (v : Site q r → ℂ) :
    v ∘ siteIndex q r ∈ holding (letters q (clock q r)) S 1 ↔
      v ∈ fixedSpace h r S := by
  rw [mem_holding,mem_fixed]
  constructor
  · intro f u hu
    funext z
    obtain ⟨x,rfl⟩ := (siteIndex q r).surjective z
    exact (evaluate h r u v x).symm.trans (congrFun (f u hu) x)
  · intro f u hu
    funext x
    exact (evaluate h r u v x).trans (congrFun (f u hu) (siteIndex q r x))

/-- Reindex the common fixed space by separating the seed and Fourier coordinates. -/
def fixedEquiv (h : 8 ∣ q) (r : ℕ) (S : Set (ZMod q)ˣ) :
    fixedSpace h r S ≃ₗ[ℂ] holding (letters q (clock q r)) S 1 where
  toFun v := ⟨v.val ∘ siteIndex q r,(fixed_iff h r S v.val).mpr v.property⟩
  invFun w := ⟨w.val ∘ (siteIndex q r).symm,by
    apply (fixed_iff h r S (w.val ∘ (siteIndex q r).symm)).mp
    have eq : (w.val ∘ (siteIndex q r).symm) ∘ siteIndex q r = w.val := by
      funext x
      exact congrArg w.val ((siteIndex q r).symm_apply_apply x)
    rw [eq]
    exact w.property⟩
  left_inv v := Subtype.ext (funext fun z =>
    congrArg v.val ((siteIndex q r).apply_symm_apply z))
  right_inv w := Subtype.ext (funext fun x =>
    congrArg w.val ((siteIndex q r).symm_apply_apply x))
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

end Butson.EightMoment
