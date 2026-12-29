module

public import BHP3SpectralBase
public import BHP3GaussRestriction
public import Mathlib.Data.Fintype.BigOperators


public section

/- Split off a line without assuming any eigenvalues are distinct.
false: e00+e01; true: e00−e11. The remaining columns are genericIn
and specialIn, in their original order. -/
namespace BHP3Rect.Spectrum

/-- A scalar coordinate and three coordinates for the cubic part. -/
abbrev Cell := Unit ⊕ Fin 3

variable {K : Type*} [CommRing K]

/-- Combine the scalar and triple coordinates in the four-bit-pair basis. -/
@[expose] def mix (s : Bool) (v : Cell → K) : Bits → K
  | (false,false) => v (.inl ()) + v (.inr 0)
  | (false,true) => if s then v (.inr 1) else v (.inl ()) - v (.inr 0)
  | (true,false) => if s then v (.inr 2) else v (.inr 1)
  | (true,true) => if s then v (.inr 0) - v (.inl ()) else v (.inr 2)

/-- Recover the scalar and triple coordinates using the supplied half factor. -/
def unmix (s : Bool) (h : K) (v : Bits → K) : Cell → K
  | .inl _ => if s then h*(v (false,false) - v (true,true))
      else h*(v (false,false) + v (false,true))
  | .inr i => if s then
      ![h*(v (false,false) + v (true,true)),v (false,true),v (true,false)] i
    else ![h*(v (false,false) - v (false,true)),v (true,false),v (true,true)] i

/-- Matrix of the local change from scalar and triple coordinates to block amplitudes. -/
def encode (s : Bool) : Matrix Bits Cell K :=
  Matrix.of fun i j => mix s (fun k => if k = j then 1 else 0) i

/-- Matrix extracting the scalar and triple coordinates from block amplitudes. -/
def extract (s : Bool) (h : K) : Matrix Cell Bits K :=
  Matrix.of fun i j => unmix s h (fun k => if k = j then 1 else 0) i

theorem bits_sum (f : Bits → K) :
    (∑ a, f a) = f (false,false) + f (false,true) + f (true,false) + f (true,true) := by
  have he (g : Bool → K) : (∑ i, g i) = g false + g true := by
    rw [show (Finset.univ : Finset Bool) = {false,true} by decide,
      Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)), Finset.sum_singleton]
  rw [Fintype.sum_prod_type, he, he, he]; ring1

theorem encode_action (s : Bool) (v : Cell → K) :
    (encode s).mulVec v = mix s v := by
  funext i
  change (∑ j : Cell, encode s i j * v j) = _
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_three]
  rcases i with ⟨a,b⟩
  cases s <;> cases a <;> cases b <;> simp [encode,mix] <;> ring1

theorem extract_action (s : Bool) (h : K) (v : Bits → K) :
    (extract s h).mulVec v = unmix s h v := by
  funext i
  change (∑ j : Bits, extract s h i j * v j) = _
  rw [bits_sum]
  rcases i with a | j
  · cases s <;> simp [extract,unmix] <;> ring1
  · fin_cases j <;> cases s <;> simp [extract,unmix] <;> ring1

theorem encode_extract {h : K} (hh : 2*h = 1) (s : Bool) :
    encode (K := K) s * extract s h = 1 := by
  apply by_action
  intro v
  rw [← Matrix.mulVec_mulVec, encode_action, extract_action, Matrix.one_mulVec]
  have a (x y : K) : h*(x+y) + h*(x-y) = x := by linear_combination x * hh
  have b (x y : K) : h*(x-y) + h*(x+y) = x := by linear_combination x * hh
  have c (x y : K) : h*(x+y) - h*(x-y) = y := by linear_combination y * hh
  funext i
  rcases i with ⟨p,q⟩
  cases s <;> cases p <;> cases q <;> simp [mix,unmix,a,b,c]

theorem extract_encode {h : K} (hh : 2*h = 1) (s : Bool) :
    extract s h * encode (K := K) s = 1 := by
  apply by_action
  intro v
  rw [← Matrix.mulVec_mulVec, extract_action, encode_action, Matrix.one_mulVec]
  have a (x : K) : h*(x+x) = x := by linear_combination x * hh
  have b (x y : K) : h*(x+y-(y-x)) = x := by linear_combination x * hh
  have d (x y : K) : h*(x+y+(y-x)) = y := by linear_combination y * hh
  funext i
  rcases i with x | j
  · cases x
    cases s <;> simp [mix,unmix,a,b]
  · fin_cases j <;> cases s <;> simp [mix,unmix,a,d]

end BHP3Rect.Spectrum
