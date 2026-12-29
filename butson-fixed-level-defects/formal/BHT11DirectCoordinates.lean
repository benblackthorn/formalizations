module

public import BHT11DirectCharacters

public section

noncomputable section
namespace BHT11Direct.Sectors
open BHT11Levels (Axis)

namespace Pairing

variable {G : Type} [AddCommGroup G] [Fintype G] (K : Pairing G)

/-- Columns first, then rows. -/
@[expose] def readTwo : (G → G → ℂ) →ₗ[ℂ] (G → G → ℂ) where
  toFun f a b := K.read (fun x => K.read (f x) b) a
  map_add' f g := by
    funext a b
    simp only [read,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    have sc (h : G → ℂ) (v : G) : K.read (c • h) v = c * K.read h v :=
      congrFun (map_smul K.transform c h) v
    funext a b
    change K.read (fun x => K.read (c • f x) b) a =
      c * K.read (fun x => K.read (f x) b) a
    have inside : (fun x => K.read (c • f x) b) = c • (fun x => K.read (f x) b) := by
      funext x
      exact sc (f x) b
    rw [inside]
    exact sc (fun x => K.read (f x) b) a

/-- Invert the two Fourier transforms, recovering the first variable before the second. -/
def writeTwo (g : G → G → ℂ) (x y : G) : ℂ :=
  K.write (fun b => K.write (fun a => g a b) x) y

theorem write_read_two (f : G → G → ℂ) : K.writeTwo (K.readTwo f) = f := by
  funext x y
  change K.write (fun b => K.write (K.read (fun t => K.read (f t) b)) x) y = f x y
  simp only [K.write_read]

theorem read_write_two (g : G → G → ℂ) : K.readTwo (K.writeTwo g) = g := by
  funext a b
  change K.read (fun x => K.read (K.write (fun t => K.write (fun j => g j t) x)) b) a =
    g a b
  simp only [K.read_write]

end Pairing

variable {q p r : ℕ} {ζ η : ℂ} [NeZero q] [NeZero p]

/-- Complex arrays on pairs of physical indices of the level and prime-word product. -/
abbrev Surface (q p r : ℕ) := Matrix (Axis q p r) (Axis q p r) ℂ

/-- Restrict to two fixed outer indices while retaining both inner residues and words. -/
@[expose] def panel (X : Surface q p r) (s k : ZMod q) (U V : Slice q p r) : ℂ :=
  X ((s,U.1),U.2) ((k,V.1),V.2)

/-- Pack two Fourier arguments with the sign convention used in the transformed row equations. -/
def key (s k : ZMod q) (A B : Slice q p r) : Cell q p r :=
  ((-A.1,-B.1),(-A.2,B.2),s,k)

/-- Extract a signed two-variable Fourier coefficient from the selected outer block. -/
@[expose] def extract (χ : Characters q p ζ η) (X : Surface q p r) (P : Cell q p r) : ℂ :=
  (χ.slice r).readTwo (panel X P.2.2.1 P.2.2.2) (-P.1.1,-P.2.1.1) (-P.1.2,P.2.1.2)

/-- Reconstruct the physical array by inverting the transform separately on each block. -/
def assemble (χ : Characters q p ζ η) (Y : Cell q p r → ℂ) : Surface q p r :=
  Matrix.of fun i j =>
    (χ.slice r).writeTwo (fun A B => Y (key i.1.1 j.1.1 A B)) (i.1.2,i.2) (j.1.2,j.2)

theorem assemble_extract (χ : Characters q p ζ η) (X : Surface q p r) :
    assemble χ (extract χ X) = X := by
  have back (s k : ZMod q) : (fun A B => extract χ X (key s k A B)) =
      (χ.slice r).readTwo (panel X s k) := by
    funext A B
    change (χ.slice r).readTwo (panel X s k) (- -A.1,- -A.2) (- -B.1,B.2) = _
    rw [neg_neg,neg_neg,neg_neg]
  apply Matrix.ext
  intro i j
  rw [assemble,Matrix.of_apply,back,Pairing.write_read_two]; rfl

theorem extract_assemble (χ : Characters q p ζ η) (Y : Cell q p r → ℂ) :
    extract χ (assemble χ Y) = Y := by
  have back (s k : ZMod q) : panel (assemble χ Y) s k =
      (χ.slice r).writeTwo (fun A B => Y (key s k A B)) := rfl
  funext P
  rw [extract,back,Pairing.read_write_two]
  change Y ((- -P.1.1,- -P.1.2),(- -P.2.1.1,P.2.1.2),P.2.2.1,P.2.2.2) = Y P
  rw [neg_neg,neg_neg,neg_neg]

/-- Same original row and column axes, no entry reordering or unit-dependent basis. -/
@[expose] def fourier (χ : Characters q p ζ η) (r : ℕ) : Surface q p r ≃ₗ[ℂ] (Cell q p r → ℂ) where
  toFun := extract χ
  invFun := assemble χ
  left_inv := assemble_extract χ
  right_inv := extract_assemble χ
  map_add' X Y := by
    funext P
    exact congrFun (congrFun (map_add (χ.slice r).readTwo
      (panel X P.2.2.1 P.2.2.2) (panel Y P.2.2.1 P.2.2.2))
      (-P.1.1,-P.2.1.1)) (-P.1.2,P.2.1.2)
  map_smul' c X := by
    funext P
    exact congrFun (congrFun (map_smul (χ.slice r).readTwo c
      (panel X P.2.2.1 P.2.2.2)) (-P.1.1,-P.2.1.1)) (-P.1.2,P.2.1.2)

end BHT11Direct.Sectors
