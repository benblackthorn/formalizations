module

public import Order25LabelsDigitReader
public import Order25LabelsGuard

public section

/- One inverse-column stencil forces the primary row coordinate to be
   affine, for each nonzero source slot. R,S are arbitrary bijections. -/
namespace LegendrePairs.QuinticTranslation.DigitSix.Placement

open LegendrePairs.QuinticTranslation.LabelGuard (Reads)

/-- The site (0,1) whose column reads the first row coordinate. -/
abbrev key : Point := (0,1)

/-- The second column difference at outer labels 0, 1 and 2 with inner coordinate zero. -/
def curve (n : Fin 6) (s : F) : F :=
  member n (s,0) v - 2*member n (s,0) u + member n (s,0) o

theorem curve_read (n : Fin 6) (i : Point) :
    curve n i.1 = member n i v - 2*member n i u + member n i o := by
  simp only [curve,member]
  ring

theorem bent (n : Fin 6) (hn : n ≠ 0) : curve n 2 - 2*curve n 1 + curve n 0 ≠ 0 :=
  (show ∀ i : Fin 6, i≠0 → curve i 2 - 2*curve i 1 + curve i 0 ≠ 0 by decide) n hn

/-- The difference of the first coordinates of the inverse images of (0,1) and the origin. -/
def slope (S : Axis) : F := (S.symm key).1 - (S.symm o).1
/-- The additive correction from the column phases at the two inverse images. -/
def offset (S : Axis) (g : Point → F) : F := g (S.symm o) - g (S.symm key)

variable {R S : Axis} {f g : Point → F} {n m : Fin 6}

theorem inverse_move (h : Reads ⟨R,S,f,g⟩ (member n) (member m)) :
    Reads ⟨R.symm,S.symm,fun i => -f (R.symm i),fun j => -g (S.symm j)⟩
      (member m) (member n) := by
  intro i j
  have e : member m (R.symm i) (S.symm j) =
      member n (R (R.symm i)) (S (S.symm j)) + f (R.symm i) + g (S.symm j) := h _ _
  change member n i j=member m (R.symm i) (S.symm j) + -f (R.symm i) + -g (S.symm j)
  rw [e,R.apply_symm_apply,S.apply_symm_apply]
  ring

theorem source_column (h : Reads ⟨R,S,f,g⟩ (member n) (member m)) (i j : Point) :
    member m i (S.symm j)=member n (R i) j+f i+g (S.symm j) := by
  have t : member m i (S.symm j) =
      member n (R i) (S (S.symm j))+f i+g (S.symm j) := h _ _
  rw [S.apply_symm_apply] at t
  exact t

theorem first_read (h : Reads ⟨R,S,f,g⟩ (member n) (member m)) (i : Point) :
    (R i).1 = member m i (S.symm key)-member m i (S.symm o)+offset S g := by
  rw [source_column h i key,source_column h i o]
  simp only [member,key,o,offset]
  ring

theorem line_read (h : Reads ⟨R,S,f,g⟩ (member n) (member m)) (z : F) :
    (R (0,z)).1=z*slope S + offset S g := by
  rw [first_read h]
  simp only [member,slope]
  ring

theorem curve_affine (h : Reads ⟨R,S,f,g⟩ (member n) (member m)) :
    ∃ b c : F, ∀ z : F, curve n (z*slope S + offset S g) = z*b+c := by
  refine ⟨(S.symm v).1 - 2*(S.symm u).1 + (S.symm o).1,
    -g (S.symm v) + 2*g (S.symm u) - g (S.symm o),?_⟩
  intro z
  rw [← line_read h z,curve_read n (R (0,z))]
  have sub (j : Point) : member n (R (0,z)) j =
      member m (0,z) (S.symm j) - f (0,z) - g (S.symm j) := by
    rw [source_column h]
    ring
  rw [sub v,sub u,sub o]
  simp only [member]
  ring

theorem parallel (h : Reads ⟨R,S,f,g⟩ (member n) (member m)) (hn : n≠0) :
    (S.symm key).1 = (S.symm o).1 := by
  apply sub_eq_zero.mp
  change slope S = 0
  by_contra nz
  have inv := (show ∀ x : F, x≠0 → x^3*x=1 by decide) (slope S) nz
  obtain ⟨b,c,read⟩ := curve_affine h
  have all (x : F) : curve n x = (x-offset S g)*(slope S)^3*b+c := by
    have e : (x-offset S g)*(slope S)^3*slope S + offset S g = x := by
      rw [mul_assoc,inv,mul_one]
      ring
    have p := read ((x-offset S g)*(slope S)^3)
    rw [e] at p
    exact p
  apply bent n hn
  rw [all 2,all 1,all 0]
  ring

theorem affine_head (h : Reads ⟨R,S,f,g⟩ (member n) (member m)) (hn : n≠0) :
    ∃ l c : F, l ≠ 0 ∧ ∀ i : Point, (R i).1 = l*i.1+c := by
  let l := (S.symm key).2 - (S.symm o).2
  have lin (i : Point) : (R i).1 = l*i.1+offset S g := by
    rw [first_read h]
    unfold member l
    rw [parallel h hn]
    ring
  refine ⟨l,offset S g,?_,lin⟩
  intro z
  obtain ⟨i,hi⟩ := R.surjective o
  obtain ⟨j,hj⟩ := R.surjective u
  have clash : (R i).1=(R j).1 := by rw [lin i,lin j,z,zero_mul,zero_mul]
  rw [hi,hj] at clash
  exact (show o.1 ≠ u.1 by decide) clash

end LegendrePairs.QuinticTranslation.DigitSix.Placement
