module

public import Order25OrbitAffineNormalize

public section

/- Both pullback permutations, both gauge terms, and the exact signs
   on the original two axes. No arbitrary choice of an actor roster. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
open TransposeJoin

/-- Make the outer affine change and divide the translated inner position by r. -/
def sheared (p y r : Five) (hp : p≠0) (hr : r≠0) (U : Lane) :
    Equiv.Perm Site where
  toFun i := (p*i.1+y,r^3*(i.2+U i.1))
  invFun i := (p^3*(i.1-y),r*i.2-U (p^3*(i.1-y)))
  left_inv i := by
    have a : p^3*(p*i.1+y-y)=i.1 := by
      calc
        _ = p*p^3*i.1 := by ring
        _ = _ := by rw [inv5 p hp,one_mul]
    change (p^3*(p*i.1+y-y),r*(r^3*(i.2+U i.1))-U (p^3*(p*i.1+y-y))) = i
    rw [a,← mul_assoc,inv5 r hr,one_mul]
    exact Prod.ext rfl (by change i.2+U i.1-U i.1=i.2; ring)
  right_inv i := by
    change (p*(p^3*(i.1-y))+y,r^3*(r*i.2-U (p^3*(i.1-y))+U (p^3*(i.1-y)))) = i
    rw [← mul_assoc,inv5 p hp,one_mul,sub_add_cancel,sub_add_cancel,
      ← mul_assoc,mul_comm (r^3) r,inv5 r hr,one_mul]

/-- Lift a pair of affine substitutions and four gauge terms to permutations and phases of sites. -/
def original (p y r z : Five) (hp : p≠0) (hr : r≠0) (c : Four) : Move :=
  ⟨sheared p y r hp hr c.2.2.1,sheared r z p hr hp c.2.2.2,
    fun i => c.1 i.1-z*(r^3*(i.2+c.2.2.1 i.1)),
    fun j => c.2.1 j.1-y*(p^3*(j.2+c.2.2.2 j.1))⟩

theorem entry (p y r z : Five) (hp : p≠0) (hr : r≠0)
    (b : Grid) (c : Four) (s u k x : Five) :
    let m := original p y r z hp hr c
    T (array b) (m.rows (s,u)) (m.cols (k,x)) + m.f (s,u) + m.g (k,x) =
      u*k+s*x+face b (r*k+z) (p*s+y)+strip c s k := by
  change p^3*(x+c.2.2.2 k)*(p*s+y)+(r*k+z)*(r^3*(u+c.2.2.1 s)) +
      face b (r*k+z) (p*s+y) + (c.1 s-z*(r^3*(u+c.2.2.1 s))) +
        (c.2.1 k-y*(p^3*(x+c.2.2.2 k))) =
      u*k+s*x+face b (r*k+z) (p*s+y)+(c.1 s+c.2.1 k+c.2.2.1 s*k+c.2.2.2 k*s)
  calc
    _ = r*r^3*(k*(u+c.2.2.1 s)) + p*p^3*(s*(x+c.2.2.2 k)) +
          face b (r*k+z) (p*s+y)+c.1 s+c.2.1 k := by ring
    _ = _ := by rw [inv5 r hr,inv5 p hp]; ring

theorem reads_raw (p y r z : Five) (hp : p≠0) (hr : r≠0)
    (b : Grid) (c : Four) :
    Reads (original p y r z hp hr c) (T (array b)) (array b) ↔ Raw p y r z b c := by
  constructor
  · intro h s k
    have e : face b s k = face b (r*k+z) (p*s+y) + strip c s k := by
      simpa only [array,zero_mul,mul_zero,zero_add] using
        (h (s,0) (k,0)).trans (entry p y r z hp hr b c s 0 k 0)
    rw [e]
    ring
  · intro h
    rintro ⟨s,u⟩ ⟨k,x⟩
    refine Eq.trans ?_ (entry p y r z hp hr b c s u k x).symm
    rw [← h s k]
    unfold array
    ring

theorem original_iff (p y r z : Five) (hp : p≠0) (hr : r≠0) (b : Grid) :
    (∃ c, Reads (original p y r z hp hr c) (T (array b)) (array b)) ↔
      b = crossed p y r z b := by
  simp only [reads_raw,raw_iff]

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
