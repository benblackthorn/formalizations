module

public import ConductorDescent.Interval.Small.Eight.Mass

/-!
# The two possible cube profiles in the Klein case after excluding the heptagon
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {ξ : ℂ} {n : ℕ}
open Strict Time
open NineSites (entry probeWeight tested)


/-- Either the row is ternary or the three parts have distinct cubes, some outside μ₅. -/
@[expose]
def Profile (k : ℕ) (v : Fin 8 → Bool × Bool) (L : Fin 8 → ℂ) (D : Fin 3 → ℂ) : Prop :=
  D = 1 ∧ IsRow 3 L ∨
    Spread v ∧ (∀ i, L i ^ 3 = D (part i)) ∧ IsRow k D ∧ D 0 = 1 ∧
      Function.Injective D ∧ ¬IsRow 5 D

theorem Profile.labels {v : Fin 8 → Bool × Bool} {L : Fin 8 → ℂ} {D : Fin 3 → ℂ}
    (form : Profile k v L D) : Triangles.Labels k D := by
  rcases form with ⟨rfl,_⟩ | ⟨_,_,g,b,l,_⟩
  · exact ⟨fun _ => one_pow k,rfl,.inl rfl⟩
  exact ⟨g,b,.inr l⟩

namespace Letters

variable (s : Letters ξ A)

theorem injective : Function.Injective (fun i => s.phases i ^ 3) := by
  intro i j e
  have eq := congrArg (fun z : ℂ => z ^ 35) e
  simp only [← pow_mul,show 3 * 35 = 105 by decide] at eq
  obtain ⟨a,b,c⟩ := s.sep
  fin_cases i <;> fin_cases j <;> simp [phases] at eq ⊢ <;> grind

theorem profiled (h : IsPrimitiveRoot ξ 105) (ha : IsRow k A)
    {v : Fin 8 → Bool × Bool} (form : s.n = 0 ∨ s.n = 700 ∧ Spread v) :
    ∃ D, Profile k v (A ∘ s.site) D := by
  rcases form with eq | ⟨eq,sp⟩
  · exact ⟨1,.inl ⟨rfl, fun i => s.ternary h eq _⟩⟩
  refine ⟨fun i => s.phases i ^ 3,.inr ⟨sp,s.cubes h eq,?_,?_,s.injective,?_⟩⟩
  · obtain ⟨a,b⟩ := s.valid ha eq
    intro i
    apply letter_pow
    fin_cases i
    · exact one_pow k
    · exact a
    exact b
  · simp [phases]
  · intro low
    have e : (s.a ^ 3) ^ 5 = 1 := low 1
    rw [← pow_mul] at e
    exact s.sep.1 (letter_of_dvd (by decide : 3 * 5 ∣ 105) e)

end Letters

end ConductorDescent.Interval.Small.EightSites
