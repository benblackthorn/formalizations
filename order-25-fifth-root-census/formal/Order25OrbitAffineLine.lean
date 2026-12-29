module

public import Order25OrbitAffineProject
import Order25OrbitAffineOrbit

public section

/- On the full nine-coordinate chart, test the original translation
   predicate, not a putative dimension of its stabilizer. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine

/-- The zero site used to choose the base row and column. -/
@[expose]
def origin : Site := (0,0)
/-- The zero coefficient grid gives the Fourier table on the plane. -/
@[expose]
def blank : Grid := ((0,0,0),(0,0,0),(0,0,0))

theorem zero_s (b : Grid) (k : Five) : face b 0 k = 0 := by simp [face,poly]
theorem zero_k (b : Grid) (s : Five) : face b s 0 = 0 := by simp [face,poly]
theorem zero_face (s k : Five) : face blank s k = 0 := by simp [blank,face,poly]

theorem marked (b : Grid) (i j : Site) :
    N (array b) origin origin i j = array b i j := by
  simp [N,origin,array,zero_s,zero_k]

/-- Additivity in one nonzero direction suffices on the prime line. -/
theorem one_step (f : Lane) (d : Five) (hd : d ≠ 0)
    (z : f 0=0) (h : ∀ s, f (s+d) = f s + f d) (s : Five) :
    f s = s*f 1 := by
  have increment (t : Five) (ht : f (t*d)=t*f d) :
      f ((t+1)*d) = (t+1)*f d := by
    rw [add_mul,one_mul,h,ht,add_mul,one_mul]
  have once : f (1*d)=1*f d := by rw [one_mul,one_mul]
  have twice := increment 1 once
  have thrice := increment (1+1) twice
  have four := increment (1+1+1) thrice
  have scalars (t : Five) : f (t*d)=t*f d := by
    rcases (show ∀ t : Five, t=0 ∨ t=1 ∨ t=1+1 ∨ t=1+1+1 ∨ t=1+1+1+1
      by decide) t with e|e|e|e|e
    · rw [e,zero_mul,zero_mul,z]
    · rw [e]; exact once
    · rw [e]; exact twice
    · rw [e]; exact thrice
    · rw [e]; exact four
  have value (t : Five) : f t = t*d^3*f d := by
    have a := scalars (t*d^3)
    rw [mul_assoc,mul_comm (d^3) d,inv5 d hd,mul_one] at a
    exact a
  rw [value s,value 1]
  ring

/-- Removing the k-linear term commutes with addition of row classes.
    A second translation direction would force the whole face to be
    a removable strip, which is impossible away from the zero grid. -/
theorem line (b : Grid) (a : Site) :
    Carries (array b) origin origin a ↔ a.1=0 ∨ b=blank := by
  constructor
  · intro h
    by_cases hd : a.1=0
    · exact Or.inl hd
    right
    let f (k s : Five) := face b s k - face b s 1*k
    have step (k s : Five) : f k (s+a.1) = f k s + f k a.1 := by
      obtain ⟨w,hw⟩ := h (s,0)
      simp only [marked] at hw
      have first : w.1 = s+a.1 := by simpa [array,zero_k] using hw (0,1)
      have norm (i : Site) :
          f k i.1 = array b i (k,0)-array b i (1,0)*k := by
        simp only [f,array]
        ring
      calc
        _ = f k w.1 := by rw [first]
        _ = (array b (s,0) (k,0)-array b (s,0) (1,0)*k) +
            (array b a (k,0)-array b a (1,0)*k) := by
          rw [norm w,hw (k,0),hw (1,0)]
          ring
        _ = _ := congrArg₂ (· + ·) (norm (s,0)).symm (norm a).symm
    apply (strip_exact b blank).mp
    refine ⟨fun _ => 0,fun _ => 0,fun s => face b s 1,fun k => f k 1,?_⟩
    intro s k
    have lin := one_step (f k) a.1 hd (by simp [f,zero_s]) (step k) s
    calc
      _ = f k s + face b s 1*k := by rw [zero_face]; unfold f; ring
      _ = _ := by rw [lin]; ring
  · intro h i
    refine ⟨(i.1+a.1,i.2+a.2),?_⟩
    intro j
    rw [marked,marked,marked]
    rcases h with h|h
    · simp only [array,h,add_zero,zero_s]
      ring
    · simp only [array,h,zero_face]
      ring

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
