module

public import ConductorDescent.Statements.NineteenCompanions
public import ConductorDescent.Boundary.Splitting
public import ConductorDescent.SmallNorm.NineteenRows

/-!
# Aligning the seventh part with a three-set of exponents
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

theorem cosets35_eq (A : Row) : cosets35 A = powerImage 35 (rowBag A) := by
  ext z
  simp [cosets35,powerImage,rowBag]

theorem punctures_eq (D : Multiset ℂ) : punctures D = SmallNorm.punctures 5 D := rfl

theorem DifferenceTriple.part {S : Finset (Fin 7)} (h : DifferenceTriple S) :
    SmallNorm.SeventhPart S := ⟨S,⟨h.1,h.2.1⟩,h.2.2,.inl rfl⟩

theorem DifferenceTriple.complement {S : Finset (Fin 7)} (h : DifferenceTriple S) :
    SmallNorm.SeventhPart Sᶜ := ⟨S,⟨h.1,h.2.1⟩,h.2.2,.inr rfl⟩

variable {k : ℕ} {A B : Row} {S : Finset (Fin 7)}

theorem vanishing_iff : VanishingRow k A ↔ SmallNorm.Three k 5 7 7 (rowBag A) := by
  constructor
  · rintro ⟨f,s,a,ha,b,hb,c,hc,h⟩
    exact ⟨f,a,ha,_,⟨s,s,b,hb,c,hc,rfl⟩,h⟩
  rintro ⟨f,a,ha,Y,⟨s,_,b,hb,c,hc,rfl⟩,h⟩
  exact ⟨f,s,a,ha,b,hb,c,hc,h⟩

theorem first_companion (h : SmallNorm.NineteenCompanion k S (rowBag B)) (size : S.card = 3) :
    B₁ k S B := by
  rcases h with ⟨_,Y,⟨_,e,a,ha,b,hb,rfl⟩,h⟩ | ⟨four,_⟩ | ⟨four,_⟩
  · exact ⟨e,a,ha,b,hb,h⟩
  all_goals omega

theorem later_companion (h : SmallNorm.NineteenCompanion k Sᶜ (rowBag B)) (size : S.card = 3) :
    B₂ k S B ∨ B₃ k S B := by
  rcases h with ⟨three,_⟩ | ⟨_,Y,⟨_,a,ha,Z,⟨_,_,b,hb,c,hc,rfl⟩,rfl⟩,h⟩ | ⟨_,b,hb,h⟩
  · rw [Finset.card_compl,Fintype.card_fin,size] at three
    contradiction
  · exact .inl ⟨a,ha,b,hb,c,hc,h⟩
  exact .inr ⟨b,hb,by simpa [punctures_eq] using h⟩

end Order19

end ConductorDescent.Statements
