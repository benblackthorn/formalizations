module

public import Cyc22FixtureFiveContrast

public section

/- The only finite row tests are on a fixed named N, a fixed first
hole 1, a fixed second key y, and the eleven possibilities for z.
Keep all three spike terms, even at a missing row key 0. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment

theorem cases11 : ∀ t : F, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨
    t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 := by decide

private theorem test_firstN (y : F) : ∀ z : F, 1≠y → 1≠z → y≠z →
    folded contrast spike firstN 1 y z = 0 →
    Triple firstH {1,y,z} := by
  rcases cases11 y with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold Triple <;> decide

private theorem test_plusN (y : F) : ∀ z : F, 1≠y → 1≠z → y≠z →
    folded contrast spike plusN 1 y z = 0 →
    Triple outerH {1,y,z} ∨ Triple skewH {1,y,z} := by
  rcases cases11 y with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold Triple <;> decide

private theorem test_minusN (y : F) : ∀ z : F, 1≠y → 1≠z → y≠z →
    folded contrast spike minusN 1 y z = 0 →
    Triple outerH {1,y,z} ∨ Triple skewH {1,y,z} := by
  rcases cases11 y with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold Triple <;> decide

private theorem test_wrongP (y : F) : ∀ z : F, 1≠y → 1≠z → y≠z →
    folded contrast spike wrongP 1 y z = 0 →
    False := by
  rcases cases11 y with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide

private theorem test_wrongM (y : F) : ∀ z : F, 1≠y → 1≠z → y≠z →
    folded contrast spike wrongM 1 y z = 0 →
    False := by
  rcases cases11 y with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide

theorem fixed_rows {N : Finset F} (choose : Candidate N) {y z : F}
    (a : 1≠y) (b : 1≠z) (yz : y≠z)
    (test : folded contrast spike N 1 y z=0) : Allowed N {1,y,z} := by
  rcases choose with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨rfl,test_firstN y z a b yz test⟩
  · exact Or.inr ⟨Or.inl rfl,test_plusN y z a b yz test⟩
  · exact Or.inr ⟨Or.inr rfl,test_minusN y z a b yz test⟩
  · exact (test_wrongP y z a b yz test).elim
  · exact (test_wrongM y z a b yz test).elim

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
