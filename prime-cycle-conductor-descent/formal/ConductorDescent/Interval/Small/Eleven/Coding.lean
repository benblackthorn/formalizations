module

public import ConductorDescent.Interval.Small.Eleven.Projection
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Writing an inverse-symmetric wave as five exponents
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
open scoped Fin.CommRing

variable {D : ℕ} [NeZero D]
variable {W : G → ℂ} {g : Fin 11 ≃ G}


/-- The numbering by residues modulo eleven carries addition to multiplication in G. -/
@[expose]
def Chart (g : Fin 11 ≃ G) : Prop := ∀ x y, g (x+y) = g x * g y

theorem chart (size : Fintype.card G = 11) : ∃ g : Fin 11 ≃ G, Chart g := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have l : Nat.card (Multiplicative (Fin 11)) = 11 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_multiplicative,Fintype.card_fin]
  let e := mulEquivOfPrimeCardEq l (show Nat.card G = 11 by rw [Nat.card_eq_fintype_card,size])
  exact ⟨Multiplicative.ofAdd.trans e.toEquiv,fun x y =>
    map_mul e (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)⟩

omit [Fintype G] in
theorem Chart.id (cg : Chart g) : g 0 = 1 := by
  have := cg 0 0
  rw [add_zero] at this
  exact (mul_left_cancel (show g 0 * g 0 = g 0 * 1 by rw [← this,mul_one]))

omit [Fintype G] in
theorem Chart.inv (cg : Chart g) (x : Fin 11) : g (-x) = (g x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← cg,neg_add_cancel,cg.id])

/-- An exponent or a zero entry at each of the eleven cyclic positions. -/
abbrev Word (D : ℕ) := Fin 11 → Option (Fin D)

/-- Decode none as zero and an exponent as the corresponding Dth root of unity. -/
@[expose]
noncomputable def read (D : ℕ) : Option (Fin D) → ℂ
  | none => 0
  | some i => root D ^ i.val

theorem injective : Function.Injective (read D) := by
  have pr := root_primitive D (NeZero.ne D)
  have nz (i : Fin D) := pow_ne_zero i.val (pr.ne_zero (NeZero.ne D))
  rintro (_ | x) (_ | y) h
  · rfl
  · exact (nz y h.symm).elim
  · exact (nz x h).elim
  · exact congrArg some (Fin.ext (pr.pow_inj x.isLt y.isLt h))

theorem read_inv (e : Option (Fin D)) : read D (e.map (-·)) = star (read D e) := by
  cases e with
  | none => simp [read]
  | some i =>
    simpa only [tone,mul_one,Option.map_some,read] using (tone_star 1 i).symm

/-- The origin is zero and inversion of the site negates each present exponent. -/
@[expose]
def Symmetric (e : Word D) := e 0 = none ∧ ∀ i, e (-i) = (e i).map (-·)

/-- Decoding the word in coordinates g recovers the wave W at every site. -/
@[expose]
def Encodes (g : Fin 11 ≃ G) (e : Word D) (W : G → ℂ) := ∀ x, W (g x) = read D (e x)

theorem Wave.code (h : Wave k q A B W) (alphabet : AllLetters D (terms W)) (cg : Chart g) :
    ∃ e : Word D, Encodes g e W ∧ Symmetric e := by
  have one (x : Fin 11) : ∃ e, W (g x) = read D e := by
    by_cases z : W (g x) = 0
    · exact ⟨none,z⟩
    have ok := alphabet _ (occurrence.mpr ⟨_,member.mpr z,rfl⟩)
    obtain ⟨d,hd,eq⟩ := (root_primitive D (NeZero.ne D)).eq_pow_of_pow_eq_one ok
    exact ⟨some ⟨d,hd⟩,eq.symm⟩
  choose e he using one
  refine ⟨e,he,injective ?_,fun i => injective ?_⟩
  · rw [← he,cg.id,h.zero]
    rfl
  rw [← he,read_inv,← he,cg.inv,h.inverse]

end ConductorDescent.Interval.Small.ElevenSites
