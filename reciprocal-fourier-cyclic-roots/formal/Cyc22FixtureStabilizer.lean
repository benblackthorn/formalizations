module

public import Cyc22FixturePhysicalShore

public section

/- Stabilizers on the original ZMod 22 shores. A centred containment
test is only necessary in general. The converse below uses the
actual label-by-label negation symmetry when it is allowed. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover

/-- Ten unit residues modulo twenty-two in increasing order. -/
@[expose]
def slope : Fin 10 → G := vec10 1 3 5 7 9 13 15 17 19 21

theorem list_unit : ∀ a e : G, e*a=1 → ∃ j, slope j=a := by decide

/-- Restriction on a listed slope preserving the centered tuple. -/
@[expose]
def Probe (X : Nine) (s : Bool) (t : G) (i : Fin 10) : Prop :=
  (∀ j, ∃ k, slope i*(9*X j-t) = 9*X k-t) →
  slope i=1 ∨ (s=true ∧ slope i= -1)

/-- Injectivity of the prototype and its slope stabilizer tests. -/
structure Rigid (X : Nine) (s : Bool) : Prop where
  inj : Function.Injective X
  test : ∀ i, Probe X s (∑ j, X j) i
  neg : s=true → ∀ i, ∃ j, X j = -X i

variable {X : Nine} {s : Bool} {a b c d e f : G}

theorem Rigid.negate (r : Rigid X s) (hs : s=true) (a c : G) :
    image9 X (-a) c = image9 X a c := by
  apply Finset.ext
  intro x
  rw [image9_mem,image9_mem]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,h⟩ := r.neg hs i
    exact ⟨j,by simp [move,h]⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨j,h⟩ := r.neg hs i
    exact ⟨j,by simp [move,h]⟩

private theorem sum_eq (r : Rigid X s) (ha : e*a=1) (hb : f*b=1)
    (same : image9 X a c = image9 X b d) :
    a*(∑ i, X i)+9*c = b*(∑ i, X i)+9*d := by
  rw [← image9_sum r.inj ha, ← image9_sum r.inj hb, same]

private theorem relative (r : Rigid X s) (ha : e*a=1) (hb : f*b=1)
    (same : image9 X a c = image9 X b d) :
    a=b ∨ (s=true ∧ a= -b) := by
  have eu : (e*b)*(f*a)=1 := by
    calc
      _ = (e*a)*(f*b) := by ring
      _ = _ := by rw [ha,hb,one_mul]
  obtain ⟨i,hi⟩ := list_unit _ _ eu
  have sm := sum_eq r ha hb same
  have ok : ∀ j, ∃ k, slope i*(9*X j-(∑ l, X l)) = 9*X k-(∑ l, X l) := by
    intro j
    have mem : move a c (X j) ∈ image9 X a c := image9_mem.mpr ⟨j,rfl⟩
    rw [same] at mem
    obtain ⟨k,hk⟩ := image9_mem.mp mem
    have rel : a*(9*X j-(∑ l, X l)) = b*(9*X k-(∑ l, X l)) := by
      calc
        _ = 9*move a c (X j) - (a*(∑ l, X l)+9*c) := by unfold move; ring
        _ = 9*move b d (X k) - (b*(∑ l, X l)+9*d) := by rw [hk,sm]
        _ = _ := by unfold move; ring
    refine ⟨k,?_⟩
    rw [hi,mul_assoc,rel,← mul_assoc,hb,one_mul]
  have z : b*slope i = a := by
    rw [hi,← mul_assoc,mul_comm b f,hb,one_mul]
  rcases r.test i ok with eq|⟨hs,eq⟩
  · left
    simpa only [eq,mul_one] using z.symm
  · right
    exact ⟨hs,by simpa only [eq,mul_neg,mul_one] using z.symm⟩

theorem Rigid.compare (r : Rigid X s) (ha : e*a=1) (hb : f*b=1)
    (same : image9 X a c = image9 X b d) :
    c=d ∧ (a=b ∨ (s=true ∧ a= -b)) := by
  have rel := relative r ha hb same
  refine ⟨?_,rel⟩
  have eq : image9 X b c = image9 X b d := by
    rcases rel with h|⟨hs,h⟩
    · simpa only [h] using same
    · simpa only [h,r.negate hs b c] using same
  have t : (9 : G)*c=9*d := add_left_cancel (sum_eq r hb hb eq)
  have u := congrArg (fun x : G => 5*x) t
  change 5*(9*c)=5*(9*d) at u
  simpa only [← mul_assoc,show (5 : G)*9=1 by decide,one_mul] using u

end Cyc22.Eleven.Fixture.Transport.Cover
end
