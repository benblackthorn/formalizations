module

public import Order25PrintedProfileMaxima
public import Order25FifthProfileStatement
import Order25LinesMoments
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi

/-! Read the profile words from the lexicographic assignment of their labels. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
namespace Roster

open ProfileData (Actor Directions aligned pull sameProfile)
open LegendrePairs.Order25.Lines (residues)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The affine coordinate attached to the original ordered inputs 0,1. -/
@[expose] def slope (e : Equiv.Perm F) : F := e 1 - e 0

/-- Subtract the image of zero and divide by the difference of the images of one and zero. -/
@[expose] def normalized (e : Equiv.Perm F) (s : F) : F :=
  (e s - e 0) / slope e

theorem slope_ne (e : Equiv.Perm F) : slope e ≠ 0 := by
  intro h
  exact (by decide : (1 : F) ≠ 0) (e.injective (sub_eq_zero.mp h))

theorem eval_read (e : Equiv.Perm F) (s : F) :
    e s = slope e * normalized e s + e 0 := by
  have h : normalized e s * slope e = e s - e 0 :=
    div_mul_cancel₀ _ (slope_ne e)
  rw [mul_comm, h]
  ring

private theorem norm_zero (e : Equiv.Perm F) : normalized e 0 = 0 := by
  simp [normalized]

private theorem norm_one (e : Equiv.Perm F) : normalized e 1 = 1 := by
  exact div_self (slope_ne e)

private theorem norm_injective (e : Equiv.Perm F) : Function.Injective (normalized e) := by
  intro s t h
  apply e.injective
  rw [eval_read e s, eval_read e t, h]

private theorem lex_zero_one : ∀ i : Fin 6,
    lexPerm i 0 = (0 : F) ∧ lexPerm i 1 = (1 : F) := by decide

private theorem fits_three : ∀ a b c : F,
    a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → c ≠ 0 → c ≠ 1 →
    a ≠ b → a ≠ c → b ≠ c →
    ∃ i : Fin 6, lexPerm i 2 = a ∧ lexPerm i 3 = b ∧ lexPerm i 4 = c := by decide

private theorem lex_inj : ∀ i j : Fin 6,
    lexPerm i 2 = lexPerm j 2 → lexPerm i 3 = lexPerm j 3 →
    lexPerm i 4 = lexPerm j 4 → i = j := by decide

/-- Every original output-permutation coset has one of the six exact lexical symbols. -/
theorem unique_symbol (e : Equiv.Perm F) :
    ∃! i : Fin 6, ∀ s : F, lexPerm i s = normalized e s := by
  have distinct {s t : F} (h : s ≠ t) : normalized e s ≠ normalized e t :=
    fun eq => h (norm_injective e eq)
  have avoid (s : F) (h0 : s ≠ 0) (h1 : s ≠ 1) :
      normalized e s ≠ 0 ∧ normalized e s ≠ 1 := by
    simpa only [norm_zero e, norm_one e] using And.intro (distinct h0) (distinct h1)
  obtain ⟨a0,a1⟩ := avoid 2 (by decide) (by decide)
  obtain ⟨b0,b1⟩ := avoid 3 (by decide) (by decide)
  obtain ⟨c0,c1⟩ := avoid 4 (by decide) (by decide)
  obtain ⟨i,h2,h3,h4⟩ := fits_three _ _ _ a0 a1 b0 b1 c0 c1
    (distinct (by decide : (2 : F) ≠ 3)) (distinct (by decide : (2 : F) ≠ 4))
    (distinct (by decide : (3 : F) ≠ 4))
  have hi (s : F) : lexPerm i s = normalized e s := by
    rcases residues s with rfl|rfl|rfl|rfl|rfl
    · exact (lex_zero_one i).1.trans (norm_zero e).symm
    · exact (lex_zero_one i).2.trans (norm_one e).symm
    · exact h2
    · exact h3
    · exact h4
  exact ⟨i,hi,fun j hj => lex_inj j i
    ((hj 2).trans h2.symm) ((hj 3).trans h3.symm) ((hj 4).trans h4.symm)⟩

/-- The unique lexicographic index of the normalized permutation in its affine output coset. -/
def symbol (e : Equiv.Perm F) : Fin 6 := Classical.choose (unique_symbol e).exists

theorem symbol_at (e : Equiv.Perm F) (s : F) :
    lexPerm (symbol e) s = normalized e s :=
  Classical.choose_spec (unique_symbol e).exists s

theorem symbol_lex (i : Fin 6) : symbol (lexPerm i) = i := by
  have ns (s : F) : normalized (lexPerm i) s = lexPerm i s := by
    simp [normalized, slope, (lex_zero_one i).1, (lex_zero_one i).2]
  exact lex_inj _ _
    ((symbol_at _ 2).trans (ns 2)) ((symbol_at _ 3).trans (ns 3))
    ((symbol_at _ 4).trans (ns 4))

/-- Identify a symbol by five explicit comparisons, with the sixth symbol as the default. -/
@[expose] def lookupSymbol (a b c : F) : Fin 6 :=
  if (a,b,c) = (2,3,4) then 0 else
  if (a,b,c) = (2,4,3) then 1 else
  if (a,b,c) = (3,2,4) then 2 else
  if (a,b,c) = (3,4,2) then 3 else
  if (a,b,c) = (4,2,3) then 4 else 5

private theorem lookup_lex : ∀ i : Fin 6,
    lookupSymbol (lexPerm i 2) (lexPerm i 3) (lexPerm i 4) = i := by decide

/-- Recover the permutation label from the normalized images of 2, 3 and 4. -/
@[expose] def computedSymbol (e : Equiv.Perm F) : Fin 6 :=
  lookupSymbol (normalized e 2) (normalized e 3) (normalized e 4)

theorem computedSymbol_eq (e : Equiv.Perm F) : computedSymbol e = symbol e := by
  simpa only [symbol_at, computedSymbol] using lookup_lex (symbol e)

private theorem affine_norm {e f : Equiv.Perm F} {a b : F}
    (h : ∀ s, f s = a * e s + b) (s : F) : normalized f s = normalized e s := by
  have hs : slope f = a * slope e := by
    change f 1 - f 0 = a * (e 1 - e 0)
    rw [h 1,h 0]
    ring
  have hz : f s - f 0 = a * (e s - e 0) := by
    rw [h s,h 0]
    ring
  apply mul_left_cancel₀ (slope_ne f)
  calc
    slope f * normalized f s = f s - f 0 := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (slope_ne f)
    _ = a * (e s - e 0) := hz
    _ = slope f * normalized e s := by
      rw [hs, mul_assoc, mul_comm (slope e), show normalized e s * slope e = e s - e 0
        from div_mul_cancel₀ _ (slope_ne e)]

theorem symbol_iff (e f : Equiv.Perm F) :
    symbol e = symbol f ↔ ∃ a b : F, a ≠ 0 ∧ ∀ s, f s = a * e s + b := by
  constructor
  · intro he
    let a := slope f / slope e
    refine ⟨a, f 0-a*e 0, div_ne_zero (slope_ne f) (slope_ne e), ?_⟩
    intro s
    have hn : normalized f s = normalized e s :=
      (symbol_at f s).symm.trans (he ▸ symbol_at e s)
    have hs : a*slope e = slope f := div_mul_cancel₀ _ (slope_ne e)
    calc
      f s = slope f*normalized f s+f 0 := eval_read f s
      _ = a*(slope e*normalized e s+e 0)+(f 0-a*e 0) := by
        rw [hn, ← hs]
        ring
      _ = _ := by rw [← eval_read e s]
  · rintro ⟨a,b,_,h⟩
    have eAt (s : F) : lexPerm (symbol e) s = lexPerm (symbol f) s :=
      (symbol_at e s).trans ((affine_norm h s).symm.trans (symbol_at f s).symm)
    exact lex_inj _ _ (eAt 2) (eAt 3) (eAt 4)

/-- Record the normalized permutation label in each of the five fibres. -/
def normalizeWord (π : Directions) : Words := fun k => symbol (π k)

theorem decode_normalized_word (w : Words) : normalizeWord (decodeWord w) = w := by
  funext k
  exact symbol_lex (w k)

theorem aligned_iff_word (π σ : Directions) :
    aligned π σ ↔ normalizeWord π = normalizeWord σ := by
  constructor
  · rintro ⟨a,b,ha,h⟩
    funext k
    exact (symbol_iff _ _).mpr ⟨a k,b k,ha k,h k⟩
  · intro h
    have per (k : F) := (symbol_iff (π k) (σ k)).mp (congrFun h k)
    let a (k : F) := Classical.choose (per k)
    have perA (k : F) : ∃ b : F, a k ≠ 0 ∧
        ∀ s, σ k s = a k * π k s + b := Classical.choose_spec (per k)
    let b (k : F) := Classical.choose (perA k)
    exact ⟨a,b,fun k => (Classical.choose_spec (perA k)).1,
      fun k => (Classical.choose_spec (perA k)).2⟩

/-- Act on the lexicographically normalized words at each key. -/
def wordPull (g : Actor) (w : Words) : Words :=
  normalizeWord (pull g (decodeWord w))

theorem wordPull_read (g : Actor) (π : Directions) :
    wordPull g (normalizeWord π) = normalizeWord (pull g π) := by
  have h : aligned (decodeWord (normalizeWord π)) π :=
    (aligned_iff_word _ _).mpr (decode_normalized_word _)
  obtain ⟨a,b,ha,hab⟩ := h
  apply (aligned_iff_word _ _).mp
  refine ⟨fun k => a (ProfileData.key g k), fun k => b (ProfileData.key g k),
    fun k => ha (ProfileData.key g k), ?_⟩
  intro k s
  exact hab (ProfileData.key g k) (g.1 s)

/-- The roster and profile actions give the same orbit relation. -/
theorem same_profile_iff_wordPull (π σ : Directions) :
    sameProfile π σ ↔ ∃ g : Actor, wordPull g (normalizeWord π) = normalizeWord σ := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,(wordPull_read g π).trans ((aligned_iff_word _ _).mp hg)⟩
  · rintro ⟨g,hg⟩
    exact ⟨g,(aligned_iff_word _ _).mpr ((wordPull_read g π).symm.trans hg)⟩

theorem word_card : Fintype.card Words = 6^5 := by
  classical
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- The finite actor can now reduce without unfolding Classical.choose. -/
@[expose] def computedPull (g : Actor) (w : Words) : Words :=
  fun k => computedSymbol (pull g (decodeWord w) k)

theorem computedPull_eq (g : Actor) (w : Words) : computedPull g w = wordPull g w := by
  funext k
  exact computedSymbol_eq _

/-- A comparison to the original row value, not its numerical maximum. -/
theorem printed_word_at (n : Fin 10) (k : F) :
    normalizeWord (printedProfile n) k = printedWord n ⟨k.val, ZMod.val_lt k⟩ :=
  symbol_lex _

end Roster
end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
