module

public import BHP3SpectralOrthogonal
public import BHP3SpectralBase

public section

/- Synthesis uses the negative phase, analysis the positive phase.
One inverse pair suffices for all letters, including the zero label. -/
namespace BHP3Rect.Spectrum

variable {K : Type*} [CommRing K]

/-- Fourier synthesis on each bit block using the negative character exponent. -/
def synth (χ : Phase K) : Matrix Site Pack K :=
  Matrix.of fun a j => if bits a = j.1 then χ.val (-pairing j.2 (coord a)) else 0

/-- Fourier analysis by the positive character, with scale `(2d)²`. -/
def read (χ : Phase K) (d : K) : Matrix Pack Site K :=
  Matrix.of fun j a => if bits a = j.1 then (2*d)^2 * χ.val (pairing j.2 (coord a)) else 0

private theorem column (χ : Phase K) (a : Site) (B : Bits) (ν : Plane) :
    synth χ a (B,ν) = expand χ ν (Pi.single B 1) a := by
  simp [synth,expand,Pi.single_apply,mul_ite]

theorem diagonalizes (χ : Phase K) (d : K) (u : F) :
    literal χ d u * synth χ =
      synth χ * Matrix.blockDiagonal (block χ d u) := by
  apply Matrix.ext
  rintro a ⟨B,ν⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [column]
  change (literal χ d u).mulVec (expand χ ν (Pi.single B 1)) a = _
  rw [intertwine, Matrix.mulVec_single_one, Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply', mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp [synth, ite_mul, expand, Matrix.col]

private theorem symmetric (x y : Plane) : pairing x y = pairing y x := by
  unfold pairing
  ring1

private theorem recover (a b : Site) :
    ((bits b,coord b) = (bits a,coord a)) ↔ a = b := by
  constructor
  · intro h
    have hh := congrArg (fun t : Pack => site t.1 t.2) h
    simpa only [site_coord] using hh.symm
  · rintro rfl
    rfl

variable [IsDomain K] {χ : Phase K} {d : K}

theorem read_synth (hn : χ.val 1 ≠ 1) (hd : 10*d = 1) : read χ d * synth χ = 1 := by
  apply Matrix.ext
  rintro ⟨A,x⟩ ⟨B,y⟩
  rw [Matrix.mul_apply, Matrix.one_apply,
    ← Equiv.sum_comp (offsets 0) (fun a => read χ d (A,x) a * synth χ a (B,y))]
  have h (j : Pack) : offsets 0 j = site j.1 j.2 := by
    change site j.1 (j.2 + 0) = _
    rw [add_zero]
  simp only [h, read, synth, Matrix.of_apply, bits_site, coord_site]
  exact sheet_pair hn hd A B x y

theorem synth_read (hn : χ.val 1 ≠ 1) (hd : 10*d = 1) : synth χ * read χ d = 1 := by
  apply Matrix.ext
  intro a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hz := sheet_pair hn hd (bits b) (bits a) (coord b) (coord a)
  simp only [recover] at hz
  refine Eq.trans ?_ hz
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  simp only [synth, read, Matrix.of_apply, eq_comm (a := bits a) (b := j.1),
    eq_comm (a := bits b) (b := j.1),
    symmetric j.2 (coord a), symmetric j.2 (coord b)]

theorem fourier (hn : χ.val 1 ≠ 1) (hd : 10*d = 1) (u : F) :
    (literal χ d u).charpoly = ∏ ν : Plane, (block χ d u ν).charpoly :=
  (transported (Fintype.card_congr (offsets 0).symm)
    (synth_read hn hd) (read_synth hn hd) (diagonalizes χ d u)).trans (product _)

end BHP3Rect.Spectrum
