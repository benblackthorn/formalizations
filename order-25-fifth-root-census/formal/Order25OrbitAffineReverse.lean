module

public import Order25OrbitAffineOrbit
public import Order25OrbitAffineLine

public section

/- Necessity, with no affine hypothesis on a Move. The two phase
   functions and the images of both origins are unrestricted. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
open TransposeJoin

variable {b c : Grid} {m : Move}

/-- Transport the unit displacement in the old row's second slot. The
    new column permutation occurs in the transported direction. -/
theorem column_first (read : Reads m (array b) (array c)) (nz : c ≠ blank) :
    ∃ r z : Five, r ≠ 0 ∧ ∀ j : Site, (m.cols j).1 = r*j.1+z := by
  let step (i : Site) := m.rows.symm ((m.rows i).1,(m.rows i).2+1)
  let R (j : Site) := (m.cols j).1 - (m.cols origin).1
  have raw (i j : Site) :
      array c (step i) j - array c i j = (m.cols j).1 + (m.f (step i)-m.f i) := by
    rw [read (step i) j,read i j]
    have slide : m.rows (step i) = ((m.rows i).1,(m.rows i).2+1) :=
      m.rows.apply_symm_apply _
    simp only [array,slide]
    ring
  have pull (i j : Site) : array c (step i) j = array c i j + R j := by
    calc
      _ = array c i j + ((array c (step i) j - array c i j) -
          (array c (step i) origin - array c i origin)) := by
        simp only [origin,array,zero_k]
        ring
      _ = _ := by rw [raw i j,raw i origin]; unfold R; ring
  have mark (j : Site) : array c (step origin) j = R j := by
    rw [pull]
    simp [origin,array,zero_s]
  have test : Carries (array c) origin origin (step origin) := by
    intro i
    refine ⟨step i,?_⟩
    intro j
    rw [marked,marked,marked,mark]
    exact pull i j
  have first := ((line c (step origin)).mp test).resolve_right nz
  have eq (j : Site) : (m.cols j).1 = (step origin).2*j.1 + (m.cols origin).1 := by
    calc
      _ = R j + (m.cols origin).1 := by unfold R; ring
      _ = _ := by rw [← mark]; simp [array,first,zero_s]
  refine ⟨(step origin).2,(m.cols origin).1,?_,eq⟩
  intro bad
  have collapse (k : Five) : k = (m.cols origin).1 := by
    simpa only [Equiv.apply_symm_apply,bad,zero_mul,zero_add] using eq (m.cols.symm (k,0))
  exact (by decide : (1 : Five) ≠ 0) ((collapse 1).trans (collapse 0).symm)

theorem row_first (read : Reads m (array b) (array c)) (nz : c ≠ blank) :
    ∃ p y : Five, p ≠ 0 ∧ ∀ i : Site, (m.rows i).1 = p*i.1+y := by
  have h := flipped read
  rw [transposed,transposed] at h
  have nonzero : tr c ≠ blank := fun e => nz (congrArg tr e)
  exact column_first h nonzero

/-- Once the two first coordinates are known, the original ordered
    (s,0),(k,0) cells already give the full residual strip. -/
theorem reduce_move (read : Reads m (array b) (array c)) (p y r z : Five)
    (row : ∀ i : Site, (m.rows i).1 = p*i.1+y)
    (col : ∀ j : Site, (m.cols j).1 = r*j.1+z) :
    c = left p y (right r z b) := by
  let U (s : Five) := (m.rows (s,0)).2
  let X (k : Five) := (m.cols (k,0)).2
  let v := discarded p y r z (tr b)
  apply (strip_exact _ _).mp
  refine ⟨fun s => m.f (s,0)+z*U s+v.1 s,fun k => m.g (k,0)+y*X k+v.2.1 k,
    fun s => r*U s+v.2.2.1 s,fun k => p*X k+v.2.2.2 k,?_⟩
  intro s k
  have src : face c s k =
      U s*(r*k+z)+(p*s+y)*X k + face b (p*s+y) (r*k+z) + m.f (s,0)+m.g (k,0) := by
    simpa only [array,U,X,row (s,0),col (k,0),zero_mul,mul_zero,zero_add]
      using read (s,0) (k,0)
  have image : face b (p*s+y) (r*k+z) =
      face (left p y (right r z b)) s k + strip v s k := by
    have id := projected p y r z (tr b) s k
    rw [face_tr,crossed,J,tr_tr] at id
    exact id
  rw [src,image]
  unfold strip
  ring

theorem pull_class (read : Reads m (array b) (array c)) (nz : c ≠ blank) :
    cl b = cl c := by
  obtain ⟨p,y,hp,row⟩ := row_first read nz
  obtain ⟨r,z,hr,col⟩ := column_first read nz
  exact same.mpr ⟨((⟨p,hp⟩,y),(⟨r,hr⟩,z)),(reduce_move read p y r z row col).symm⟩

/-- The zero chart is included exactly once. Reverse the physical
    move if necessary; do not assert line uniqueness at the zero chart. -/
theorem ordinary_iff (b c : Grid) : Ordinary (array b) (array c) ↔ cl b=cl c := by
  refine ⟨?_,physical_of_same⟩
  rintro ⟨m,h⟩
  by_cases hc : c=blank
  · by_cases hb : b=blank
    · rw [hb,hc]
    · exact (pull_class (reversed h) hb).symm
  · exact pull_class h hc

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
