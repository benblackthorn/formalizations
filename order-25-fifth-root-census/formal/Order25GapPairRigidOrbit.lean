module

public import Order25GapPairRigidEquivalence

public section

/- An orbit invariant on the ordered triples. The two isolated square classes
   survive even with arbitrary phases. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Choose a multiplier whose square sends a into the representatives 0, 1 and 2. -/
@[expose]
def chooseRoot (a : F) : F := if a=3 ∨ a=4 then 2 else 1
/-- The representative of a modulo multiplication by nonzero squares. -/
@[expose]
def residue (a : F) : F := (chooseRoot a)^2*a
/-- Preserve zero and normalize each nonzero cubic coefficient to one. -/
@[expose]
def bit (a : F) : F := if a=0 then 0 else 1

theorem live_root : ∀ a : F, chooseRoot a ≠ 0 := by decide
theorem stable_residue : ∀ a t : F, t ≠ 0 → residue (t^2*a) = residue a := by decide

/-- Normalize the cubic coefficients and choose the remaining representative of the leading term. -/
@[expose]
def canon (z : Params) : Params :=
  if z.2.1=0 then (residue z.1,0,bit z.2.2) else
  if z.2.2=0 then (residue z.1,1,0) else (z.1*(z.2.1*z.2.2)^2,1,1)

theorem scaled (α β a b c : F) :
    scale α β (a,b,c) =
      ((α*β)^2*a,(α*β)^2*β*b,(α*β)^2*α*c) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change α^2*β^2*a = (α*β)^2*a; ring
  · change α^2*β^3*b = (α*β)^2*β*b; ring
  · change α^3*β^2*c = (α*β)^2*α*c; ring

theorem preserve {α β : F} (ha : α ≠ 0) (hb : β ≠ 0) (z : Params) :
    canon (scale α β z) = canon z := by
  rcases z with ⟨a,b,c⟩
  have n := mul_ne_zero ha hb
  have t : (α*β)^12 = 1 := by
    rw [show (12:ℕ) = 4*3 from rfl,pow_mul,Strips.fourth n,one_pow]
  have zB : (α*β)^2*β*b = 0 ↔ b=0 := by
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero _ n) hb),
      fun h => by rw [h,mul_zero]⟩
  have zC : (α*β)^2*α*c = 0 ↔ c=0 := by
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero _ n) ha),
      fun h => by rw [h,mul_zero]⟩
  have hc :
      (α*β)^2*a*((α*β)^2*β*b*((α*β)^2*α*c))^2 = a*(b*c)^2 := by
    calc
      _ = (α*β)^12*(a*(b*c)^2) := by ring
      _ = _ := by rw [t,one_mul]
  rw [scaled]
  simp only [canon,bit,zB,zC,stable_residue a (α*β) n,hc]

theorem ordinary_invariant {z w : Params} (h : Compare (shifted z) (shifted w)) :
    canon z = canon w := by
  obtain ⟨α,β,ha,hb,rfl⟩ := (compare_scale z w).mp h
  exact (preserve ha hb z).symm

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid
end
