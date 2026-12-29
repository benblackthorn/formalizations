module

public import Cyc22FixtureFiveOpposite

public section

/- The five literal minority choices after the moment screen.
The last two will be excluded, not identified with the first three. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- First four-residue moment pattern at two, three, eight and nine. -/
@[expose]
def firstN : Finset F := {2,3,8,9}
/-- Positive four-residue pattern at two, four, five and six. -/
@[expose]
def plusN  : Finset F := {2,4,5,6}
/-- Negative four-residue pattern at five, six, seven and nine. -/
@[expose]
def minusN : Finset F := {5,6,7,9}
/-- Additional positive candidate at two, five, six and seven. -/
@[expose]
def wrongP : Finset F := {2,5,6,7}
/-- Additional negative candidate at four, five, six and nine. -/
@[expose]
def wrongM : Finset F := {4,5,6,9}

/-- Five candidate four-sets for the moment calculation. -/
@[expose]
def Candidate (N : Finset F) : Prop :=
  N=firstN ∨ N=plusN ∨ N=minusN ∨ N=wrongP ∨ N=wrongM

private def four (k : ℕ) (a b c : F) : F :=
  mu k a + (mu k (-a) + (mu k b + mu k c))

private def check_pair (a : F) : Prop :=
  ∀ b c : F, b≠c → b≠a → b≠ -a → c≠a → c≠ -a → Apart b → Apart c →
    four 0 a b c=0 → (four 1 a b c=0 ∨ four 2 a b c=0) →
      Candidate {a,-a,b,c}

private theorem pairs {a : F} (nz : a≠0) (ha : Apart a) : check_pair a := by
  have split : ∀ t : F, t≠0 → t≠1 → t≠ -1 →
      t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by decide
  rcases split a nz ha.1 ha.2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold check_pair Candidate Apart <;> decide

private theorem mu_cases {N : Finset F} {x y z : F} (xy : x≠y)
    (one : h1 x y z * total 1 N = 0) (two : h2 x y z * total 2 N = 0) :
    total 1 N=0 ∨ total 2 N=0 := by
  by_cases h : total 1 N=0
  · exact Or.inl h
  refine Or.inr ((mul_eq_zero.mp two).resolve_left ?_)
  have hz : z= -(x+y) := by
    have a := (mul_eq_zero.mp one).resolve_right h
    calc
      _ = h1 x y z - (x+y) := by unfold h1; ring
      _ = _ := by rw [a,zero_sub]
  rw [hz]
  exact (by decide : ∀ i j : F, i≠j → h2 i j (-(i+j))≠0) x y xy

theorem classify_column {K : Type} [Field K] [CharZero K] {W : K}
    (hw : IsPrimitiveRoot W 11) {N : Finset F} {x y z : F}
    (size : N.card=4) (away : Outside N)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (vanish : folded (wave W) spike N x y z = 0) : Candidate N := by
  obtain ⟨m0,m1,m2⟩ := necessary_digits hw xy xz yz vanish
  have side := mu_cases xy m1 m2
  obtain ⟨a,nz,ha,hn⟩ := opposite_key size away m0
  have check := pairs nz (away a ha)
  obtain ⟨b,c,bc,ba,bn,ca,cn,rfl⟩ := peel_opposite size nz ha hn
  have dist : a≠ -a := (by decide : ∀ u : F, u≠0 → u≠ -u) a nz
  have add (k : ℕ) : total k {a,-a,b,c} = four k a b c := by
    unfold total four
    rw [Finset.sum_insert (by simp [dist,ba.symm,ca.symm] : a ∉ ({-a,b,c} : Finset F)),
        Finset.sum_insert (by simp [bn.symm,cn.symm] : -a ∉ ({b,c} : Finset F)),
        Finset.sum_insert (by simp [bc] : b ∉ ({c} : Finset F)),Finset.sum_singleton]
  simp only [add] at m0 side
  exact check b c bc ba bn ca cn (away b (by simp)) (away c (by simp)) m0 side

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
