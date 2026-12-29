module

public import BHP12ExceptionalClock

public section

/- Slotwise kernel calculation. The four labels 0,1,2,3 stand for 1,p,q,r in the
   first copy. The second copy is retained; the embedded Klein subgroup
   acts trivially there. Nothing here asserts membership of all labels. -/
namespace Butson.DirectionLaw.Exceptional.Isolation

open Butson.DirectionLaw.Exceptional.Clock

/-- Cyclic label for the permutation of the three nonidentity Klein elements. -/
abbrev Phase := Fin 3
/-- Two local maps of the quintic frequencies at each of the five clock sites. -/
abbrev Box := F → (F → F) × (F → F)

/-- One of the four Klein permutations of the nonzero frequencies, fixing zero. -/
@[expose] def ray (v : Fin 4) (d : F) : F :=
  if v = 0 then d else if v = 1 then Clock.row 2 1 4 3 d
  else if v = 2 then Clock.row 3 4 1 2 d else Clock.row 4 3 2 1 d

/-- Composition law on the four labels of the Klein group. -/
@[expose] def mix (v u : Fin 4) : Fin 4 :=
  if v = u then 0 else if v = 0 then u else if u = 0 then v else 2-v-u

/-- Cycle the three nonidentity labels while fixing the identity. -/
@[expose] def spin (v : Fin 4) : Fin 4 := if v = 0 then 0 else if v = 3 then 1 else v+1
/-- Rotate the Klein labels by the specified number of steps modulo three. -/
@[expose] def turn (c : Phase) (v : Fin 4) : Fin 4 :=
  if c = 0 then v else if c = 1 then spin v else spin (spin v)

theorem turns : ∀ a b : Phase, ∀ v : Fin 4, turn (a+b) v = turn a (turn b v) := by decide
theorem klein : ∀ v u : Fin 4, ∀ d : F, ray v (ray u d) = ray (mix v u) d := by decide
private theorem square : ∀ v : Fin 4, mix v v = 0 := by decide
private theorem still : ∀ c : Phase, turn c 0 = 0 := by decide

/- A at arrival rotates p→q→r, B⁻¹ at departure rotates backwards,
   and the departure of T (the p label) centralizes all three. -/

/-- Compose the two local maps independently at every clock site. -/
@[expose] def mul (x y : Box) : Box := fun i =>
  (fun d => (x i).1 ((y i).1 d), fun d => (x i).2 ((y i).2 d))

/-- Both local maps are the identity at every site. -/
@[expose] def one : Box := fun _ => (id,id)
/-- Apply the selected Klein permutation on the first copy only at each site. -/
@[expose] def load (v : F → Fin 4) : Box := fun i => (ray (v i),id)
/-- Apply the same first nonidentity Klein element at all five sites of the first copy. -/
@[expose] def stock : Box := load (fun _ => 1)
/-- The first local maps intertwine Klein actions according to the given rotation labels. -/
@[expose] def carry (x : Box) (c : F → Phase) : Prop :=
  ∀ i v d, (x i).1 (ray v d) = ray (turn (c i) v) ((x i).1 d)

/-- Conjugate a local action using a supplied inverse pair. -/
def conjugate (x xr z : Box) : Box := mul (mul x z) xr

/- z is its own inverse in each application below. -/
/-- Multiply a conjugated involution by the original involution. -/
def bracket (x xr z : Box) : Box := mul (conjugate x xr z) z

theorem compose (v u : F → Fin 4) :
    mul (load v) (load u) = load (fun i => mix (v i) (u i)) := by
  funext i
  apply Prod.ext
  · funext d
    exact klein (v i) (u i) d
  · rfl

theorem rotate {x xr : Box} {c : F → Phase} (hx : mul x xr = one)
    (h : carry x c) (v : F → Fin 4) :
    conjugate x xr (load v) = load (fun i => turn (c i) (v i)) := by
  funext i
  apply Prod.ext
  · funext d
    have e : (x i).1 ((xr i).1 d) = d := congrArg (fun a : Box => (a i).1 d) hx
    change (x i).1 (ray (v i) ((xr i).1 d)) = ray (turn (c i) (v i)) d
    rw [h i, e]
  · funext d
    have e := congrArg (fun a : Box => (a i).2 d) hx
    exact e

/-- Opposite ternary increments at the two chosen clock sites. -/
@[expose] def edge (i j b : F) : Phase := if b = i then 1 else if b = j then 2 else 0
/-- Klein labels three and two at the selected sites, with identity elsewhere. -/
def two (i j b : F) : Fin 4 := if b = i then 3 else if b = j then 2 else 0
/-- Place one Klein label at a single chosen clock site. -/
@[expose] def atSlot (i : F) (v : Fin 4) (b : F) : Fin 4 := if b = i then v else 0

theorem two_sites {i j : F} {x xr : Box} (hx : mul x xr = one)
    (h : carry x (edge i j)) : bracket x xr stock = load (two i j) := by
  rw [bracket, stock, rotate hx h, compose]
  apply congrArg load
  funext b
  by_cases e : b = i
  · simp only [edge, two, ite_eq_left e]; rfl
  by_cases f : b = j
  · simp only [edge, two, ite_eq_right e, ite_eq_left f]; rfl
  · simp only [edge, two, ite_eq_right e, ite_eq_right f]; rfl

theorem one_site {i j k : F} {x xr y yr : Box} (hjk : j ≠ k)
    (hx : mul x xr = one) (h : carry x (edge i j))
    (hy : mul y yr = one) (g : carry y (edge i k)) :
    bracket y yr (bracket x xr stock) = load (atSlot i 2) := by
  rw [two_sites hx h, bracket, rotate hy g, compose]
  apply congrArg load
  funext b
  by_cases e : b = i
  · simp only [edge, two, atSlot, ite_eq_left e]; rfl
  by_cases f : b = j
  · have n : b ≠ k := fun r => hjk (f.symm.trans r)
    simp only [edge, two, atSlot, ite_eq_right e, ite_eq_left f, ite_eq_right n]; rfl
  · simp only [two, atSlot, ite_eq_right e, ite_eq_right f, still]; rfl

private theorem rotated_site {i j : F} {x xr : Box} (hx : mul x xr = one)
    (h : carry x (edge i j)) :
    conjugate x xr (load (atSlot i 2)) = load (atSlot i 3) := by
  rw [rotate hx h]
  apply congrArg load
  funext b
  by_cases e : b = i
  · simp only [edge, atSlot, ite_eq_left e]; rfl
  · simp only [atSlot, ite_eq_right e, still]

private theorem product_site (i : F) (v u : Fin 4) :
    mul (load (atSlot i v)) (load (atSlot i u)) = load (atSlot i (mix v u)) := by
  rw [compose]
  apply congrArg load
  funext b
  by_cases e : b = i
  · simp only [atSlot, ite_eq_left e]
  · simp only [atSlot, ite_eq_right e, square]

/- An actual lift and inverse in the zero-shift image. The right-inverse
   equation alone suffices for the calculation. Only the C₃ projection
   of the difference class in C₃ × C₂ is used by carry. -/
/-- A zero-displacement action with a right inverse implements the prescribed two-site rotation. -/
@[expose] def Lift (K : Box → Prop) (i j : F) : Prop :=
  ∃ x xr, K x ∧ K xr ∧ mul x xr = one ∧ carry x (edge i j)

variable {K : Box → Prop}

theorem isolate (hm : ∀ {x y}, K x → K y → K (mul x y)) (hp : K stock)
    (i j k : F) (hjk : j ≠ k) (lx : Lift K i j) (ly : Lift K i k) :
    ∀ v : Fin 4, K (load (atSlot i v)) := by
  obtain ⟨x,xr,mx,mxr,hx,h⟩ := lx
  obtain ⟨y,yr,my,myr,hy,g⟩ := ly
  have mz : K (bracket x xr stock) := hm (hm (hm mx hp) mxr) hp
  have ms : K (bracket y yr (bracket x xr stock)) := hm (hm (hm my mz) myr) mz
  rw [one_site hjk hx h hy g] at ms
  have mr : K (conjugate x xr (load (atSlot i 2))) := hm (hm mx ms) mxr
  rw [rotated_site hx h] at mr
  have mp := hm ms mr
  have me := hm ms ms
  rw [product_site] at mp
  rw [product_site] at me
  have allV : ∀ v : Fin 4, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide
  intro v
  rcases allV v with rfl | rfl | rfl | rfl
  · exact me
  · exact mp
  · exact ms
  · exact mr

/- Only two projected difference classes at each slot are needed.
   The lifts themselves may have arbitrary Klein components. -/
theorem each_slot (hm : ∀ {x y}, K x → K y → K (mul x y)) (hp : K stock)
    (lifts : ∀ i : F, Lift K i (i+3) ∧ Lift K i (i-3)) (i : F) :
    ∀ v : Fin 4, K (load (atSlot i v)) := by
  have diff : ∀ b : F, b+3 ≠ b-3 := by decide
  exact isolate hm hp i _ _ (diff i) (lifts i).1 (lifts i).2

end Butson.DirectionLaw.Exceptional.Isolation
