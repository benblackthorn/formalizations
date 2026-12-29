module

public import Order25OrbitAffineActor
import Order25OrbitAffineRanks

public section

/- Ordered affine labels, genuine fibre permutation and coordinate counts.
   Never reduce a Fintype over a grid or a connector assignment. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
open TransposeJoin

/-- The fixed dimension depends on the slope and, for slope one, on whether the offset vanishes. -/
@[expose]
def freeDim (t z : Five) : ℕ :=
  if t=1 then (if z=0 then 6 else 2) else if t=4 then 3 else 1

theorem all_twenty (t z : Five) (ht : t≠0) :
    Fintype.card (Fixed (J t z)) = 5^freeDim t z := by
  rw [Fintype.card_congr (centredEquiv t z)]
  by_cases h1 : t=1
  · subst t
    by_cases hz : z=0
    · rw [show offset 1 z=0 by simp [offset,hz],
          ← Fintype.card_congr identityFree]
      simp [freeDim,hz,Triple,Five,Fintype.card_prod,ZMod.card]
    · rw [show offset 1 z=1 by simp [offset,hz],
          ← Fintype.card_congr translationFree]
      simp [freeDim,hz,Five,Fintype.card_prod,ZMod.card]
  · rw [show offset t z=0 by simp [offset,h1]]
    by_cases h4 : t=4
    · subst t
      rw [← Fintype.card_congr reflectionFree]
      simp [freeDim,h1,Triple,Five,Fintype.card_prod,ZMod.card]
    · have h := (show ∀ x : Five, x≠0 → x≠1 → x≠4 → x=2 ∨ x=3 by decide)
        t ht h1 h4
      rw [← Fintype.card_congr (fourthFree t h)]
      simp [freeDim,h1,h4,Five,ZMod.card]

private theorem nonzero : ∀ r p : Five, r≠0 → p≠0 →
    r*p≠0 ∧ r*p^3≠0 := by decide

/-- For fixed α this sends the actual ordered label β to β∘α. -/
@[expose]
def post (a : Aff) : Aff ≃ Aff where
  toFun b :=
    (⟨b.1.val*a.1.val,by exact (nonzero _ _ b.1.property a.1.property).1⟩,
     b.1.val*a.2+b.2)
  invFun c :=
    (⟨c.1.val*a.1.val^3,by exact (nonzero _ _ c.1.property a.1.property).2⟩,
     c.2-c.1.val*a.1.val^3*a.2)
  left_inv b := by
    have e : b.1.val*a.1.val*a.1.val^3 = b.1.val := by
      rw [mul_assoc,inv5 _ a.1.property,mul_one]
    refine Prod.ext (Subtype.ext e) ?_
    change b.1.val*a.2+b.2-b.1.val*a.1.val*a.1.val^3*a.2 = b.2
    rw [e]
    ring
  right_inv c := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change c.1.val*a.1.val^3*a.1.val=c.1.val
      rw [mul_assoc,mul_comm (a.1.val^3) a.1.val,inv5 _ a.1.property,mul_one]
    · change c.1.val*a.1.val^3*a.2+(c.2-c.1.val*a.1.val^3*a.2)=c.2
      ring

/-- Grids whose transpose returns to the same table by the given affine pair and some gauge. -/
abbrev Ordered (a b : Aff) :=
  {x : Grid // ∃ c : Four,
    Reads (original a.1.val a.2 b.1.val b.2 a.1.property b.1.property c)
      (T (array x)) (array x)}

/-- Identify the table equations for the ordered pair with the fixed grids of the crossed action. -/
def toCrossed (a b : Aff) :
    Ordered a b ≃ Fixed (crossed a.1.val a.2 b.1.val b.2) where
  toFun x := ⟨x.val,(original_iff a.1.val a.2 b.1.val b.2
    a.1.property b.1.property x.val).mp x.property⟩
  invFun x := ⟨x.val,(original_iff a.1.val a.2 b.1.val b.2
    a.1.property b.1.property x.val).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Replace the affine pair by its composite in the fixed-point equation with transpose. -/
def normalized (a b : Aff) : Ordered a b ≃ Fixed (J (post a b).1.val (post a b).2) :=
  (toCrossed a b).trans (pairEquiv a.1.val a.2 b.1.val b.2 a.1.property)

/-- Enumerate the ordered solutions through the fixed grids of the normalized transformation. -/
@[instance_reducible] noncomputable def orderedTable (a b : Aff) : Fintype (Ordered a b) :=
  Fintype.ofEquiv (Fixed (J (post a b).1.val (post a b).2)) (normalized a b).symm

/-- Count the grids that return to themselves under transpose and the ordered substitutions. -/
@[expose]
noncomputable def orderedCount (a b : Aff) : ℕ :=
  @Fintype.card (Ordered a b) (orderedTable a b)

/-- The number of fixed grids, five raised to the fixed dimension of the affine substitution. -/
@[expose]
def weight (c : Aff) : ℕ := 5^freeDim c.1.val c.2

theorem ordered_count (a b : Aff) : orderedCount a b = weight (post a b) := by
  let := orderedTable a b
  exact (Fintype.card_congr (normalized a b)).trans
    (all_twenty (post a b).1.val (post a b).2 (post a b).1.property)

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
