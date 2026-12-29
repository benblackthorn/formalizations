module

public import Order25PrintedProfileCoverage
public import Order25ProfileOrdinaryFibre
import Order25FifthProfileClassification
import Order25FifthProfileChart
import Order25LinesReach
import Order25LinesClasses

/-! Decompose the ordinary classes with a row translation into disjoint profile fibres. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open LegendrePairs.Order25.Lines.Orbit (Classes q onto point point_onto same reach_iff)
open LegendrePairs.Order25.Lines (ordinary_iff_reach)
open LegendrePairs.Order25.Lines.Orbit.Pointed (OrdinaryFibre)
open ProfileData (Directions Offsets panel raw classes individual reverse self sameProfile)

private def paneCode (π : Directions) (D : Offsets) : Classes := q (point (ProfileData.chart π D))

private theorem paneCode_eq (π σ : Directions) (D E : Offsets) :
    paneCode π D = paneCode σ E ↔
      LegendrePairs.Order25.FifthCensus.ordinary (panel π D) (panel σ E) := by
  change q (point (ProfileData.chart π D)) = q (point (ProfileData.chart σ E)) ↔ _
  rw [same]
  exact (reach_iff (ProfileData.chart π D) (ProfileData.chart σ E)).symm.trans
    ((ordinary_iff_reach _ _).symm.trans (classes π σ D E).symm)

private theorem other_way {π σ : Directions} (h : sameProfile π σ) :
    sameProfile σ π := by
  obtain ⟨E,e⟩ := (individual π σ 0).mp h
  exact (individual σ π E).mpr ⟨0,reverse e⟩

private def fibreMap (i : Fin 10) : OrdinaryFibre (printedProfile i) → Classes :=
  Quot.lift (paneCode (printedProfile i))
    (fun D E h => (paneCode_eq _ _ D E).mpr h)

private def joined : (Σ i : Fin 10, OrdinaryFibre (printedProfile i)) → Classes :=
  fun x => fibreMap x.1 x.2

private theorem joined_injective : Function.Injective joined := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  obtain ⟨D,rfl⟩ := Quot.exists_rep x
  obtain ⟨E,rfl⟩ := Quot.exists_rep y
  have e := (paneCode_eq (printedProfile i) (printedProfile j) D E).mp h
  have hi := (individual _ _ D).mpr ⟨E,e⟩
  have hj := (individual (printedProfile j) (printedProfile j) E).mpr ⟨E,self _ _⟩
  obtain ⟨k,_,unique⟩ := ten_representatives (printedProfile j)
  have ij : i=j := (unique i hi).trans (unique j hj).symm
  subst j
  apply congrArg (Sigma.mk i)
  exact Quot.sound e

private theorem joined_surjective : Function.Surjective joined := by
  intro c
  obtain ⟨x,rfl⟩ := onto c
  obtain ⟨C,rfl⟩ := point_onto x
  let D : Offsets := fun s k => C.D k s
  obtain ⟨i,hi,_⟩ := ten_representatives C.π
  obtain ⟨E,e⟩ := (individual C.π (printedProfile i) D).mp (other_way hi)
  refine ⟨⟨i,Quot.mk _ E⟩,?_⟩
  have ee := (paneCode_eq C.π (printedProfile i) D E).mpr e
  have hc : ProfileData.chart C.π D = C := by
    cases C
    rfl
  change paneCode (printedProfile i) E = q (point C)
  unfold paneCode at ee
  rw [hc] at ee
  exact ee.symm

/-- Decompose the ordinary row classes into the ten disjoint profile fibres. -/
def printedFibresEquiv : (Σ i : Fin 10, OrdinaryFibre (printedProfile i)) ≃ Classes :=
  Equiv.ofBijective joined ⟨joined_injective,joined_surjective⟩

theorem printedFibres_same_card :
    Nat.card (Σ i : Fin 10, OrdinaryFibre (printedProfile i)) = Nat.card Classes :=
  Nat.card_congr printedFibresEquiv

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
