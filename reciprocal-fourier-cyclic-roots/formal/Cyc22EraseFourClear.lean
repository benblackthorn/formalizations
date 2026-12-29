module

public import Cyc22EraseFourMix

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Pairwise distinctness conditions for the four slice indices. -/
structure Slice (M : Finset Key) (r s t u : Key) : Prop where
  rs : r ≠ s
  rt : r ≠ t
  ru : r ≠ u
  st : s ≠ t
  su : s ≠ u
  tu : t ≠ u
  all : M = {r,s,t,u}

/-- Leg vector at the exponent assigned to a face index. -/
@[expose] def face (e : Key → ℕ) (v t : Key) := limb (e t) v

/-- Reduced determinant at the exponents of three face indices. -/
@[expose] def normFace (e : Key → ℕ) (v j l c x y z : Key) := reduced (e x) (e y) (e z) v j l c

/-- Paired triple expression formed from left and right reduced faces. -/
@[expose] def grain (v j l a b d c r s t u : Key) :=
  triples (normFace left v j l c) (normFace right a b d c) r s t u

theorem pair_dvd (f g : Key → ℕ) (v a j l b d r s t u : Key) :
    B^6 ∣ pairs (pairsOf j l (face f v)) (pairsOf b d (face g a)) r s t u := by
  have each (x y : Key) :
      B^6 ∣ pairsOf j l (face f v) x y * pairsOf b d (face g a) x y := by
    have e := mul_dvd_mul (two_factor (f x) (f y) v j l) (two_factor (g x) (g y) a b d)
    rw [← pow_add] at e
    exact e
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (each r s) (each r t))
    (each r u)) (each s t)) (each s u)) (each t u)

theorem take_factors (f : Key → ℕ) (v j l c x y z : Key) :
    triplesOf j l c (face f v) x y z = B^6 * normFace f v j l c x y z :=
  read_three (f x) (f y) (f z) v j l c

variable {M : Finset Key} {r s t u : Key}

theorem as_column (s4 : Slice M r s t u) (v a k : Key) :
    (fun h => liftD M v a h k) = mix (face left v) (face right a) r s t u k := by
  have x : r ∉ ({s,t,u} : Finset Key) := by simp [s4.rs,s4.rt,s4.ru]
  have y : s ∉ ({t,u} : Finset Key) := by simp [s4.st,s4.su]
  have z : t ∉ ({u} : Finset Key) := by simp [s4.tu]
  funext h
  rw [liftD, s4.all, Finset.sum_insert x, Finset.sum_insert y, Finset.sum_insert z,
    Finset.sum_singleton]; rfl

theorem lower (s4 : Slice M r s t u) (v j l a b d : Key) :
    B^6 ∣ cut (liftD M v a) j l b d := by
  change B^6 ∣ wedge j l (fun h => liftD M v a h b) (fun h => liftD M v a h d)
  rw [as_column s4, as_column s4, pairs_mix]
  exact pair_dvd _ _ _ _ _ _ _ _ _ _ _ _

theorem upper (s4 : Slice M r s t u) (v j l a b d c : Key) :
    major (liftD M v a) j l b d c = B^12 * grain v j l a b d c r s t u := by
  change bracket j l c (fun h => liftD M v a h b) (fun h => liftD M v a h d)
    (fun h => liftD M v a h c) = _
  rw [as_column s4, as_column s4, as_column s4, triples_mix]
  simp only [grain,triples,take_factors]
  ring

/-- The ordered Board itself forces the four-digit obstruction. In
particular the rank problem does not acquire a Cauchy–Binet premise. -/
theorem ordered {q : ℂ} (hq : IsPrimitiveRoot q 22) {w : MapKey}
    {p : LayerPair} {c a b d v j l : Key} (data : Board q w M p c a b d v j l)
    (s4 : Slice M r s t u) : Lost (grain v j l a b d c r s t u) := by
  obtain ⟨C,h⟩ := lower s4 v j l a b d
  exact integral_law hq data (upper s4 v j l a b d c) h

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
