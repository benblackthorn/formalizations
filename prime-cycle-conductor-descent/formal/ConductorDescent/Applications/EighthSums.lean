module

public import ConductorDescent.Applications.EighthDictionary

/-!
# Sums of choices from several score sets

Only the multiset of pool numbers matters for the sum of
the eight contributions. The two groups of four may thus
be chosen independently of the order of the columns.
-/

public section

namespace ConductorDescent.Pentagon.Eighth

open Quarter

/-- Sum in the comparison ring with one choice per pool. -/
@[expose]
def Attains : List ℕ → Value → Prop
  | [], v => v = 0
  | i :: is, v => ∃ u ∈ pool i, ∃ w, Attains is w ∧ v = (u : Value) + w

variable {xs ys : List ℕ} {v w : Value}

theorem Attains.one {i u : ℕ} (h : u ∈ pool i) : Attains [i] (u : Value) :=
  ⟨u,h,0,rfl,(add_zero _).symm⟩

theorem Attains.append (hx : Attains xs v) (hy : Attains ys w) :
    Attains (xs ++ ys) (v+w) := by
  induction xs generalizing v with
  | nil =>
    rw [Attains] at hx
    rw [List.nil_append, hx, zero_add]
    exact hy
  | cons i is ih =>
    obtain ⟨u,hu,x,hx,rfl⟩ := hx
    exact ⟨u,hu,x+w,ih hx,add_assoc _ _ _⟩

theorem Attains.split (h : Attains (xs ++ ys) v) :
    ∃ x y, Attains xs x ∧ Attains ys y ∧ v = x+y := by
  induction xs generalizing v with
  | nil => exact ⟨0,v,rfl,h,(zero_add _).symm⟩
  | cons i is ih =>
    obtain ⟨u,hu,z,hz,rfl⟩ := h
    obtain ⟨x,y,hx,hy,rfl⟩ := ih hz
    exact ⟨u+x,y,⟨u,hu,x,hx,rfl⟩,hy,(add_assoc _ _ _).symm⟩

theorem Attains.permute (h : Attains xs v) (hp : xs.Perm ys) : Attains ys v := by
  induction hp generalizing v with
  | nil => exact h
  | cons i _ ih =>
    obtain ⟨u,hu,w,hw,rfl⟩ := h
    exact ⟨u,hu,w,ih hw,rfl⟩
  | swap i j is =>
    obtain ⟨u,hu,_,⟨z,hz,x,hx,rfl⟩,rfl⟩ := h
    exact ⟨z,hz,u+x,⟨u,hu,x,hx,rfl⟩,add_left_comm _ _ _⟩
  | trans _ _ ih jk => exact jk (ih h)

end ConductorDescent.Pentagon.Eighth
