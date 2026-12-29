module

public import Cyc22BandEightOneRepeatMountReadback

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open AdjFold.Twelve (opp)

/-- Common literal chart data used for injection only. It is independent of
row overlap, positivity, any modular screen, and table size. -/
abbrev MountChartGeometry (A : OneRepeatNormalizedChart) : Prop :=
  (A.Zᶜ : Finset K).card=6 ∧ A.C.card=5 ∧ A.N.card=3 ∧
    A.C∩A.N={A.h} ∧ A.N.erase A.h={-1,1} ∧ A.H=(A.C∪A.N)ᶜ

private theorem mount_major_row_card {A : OneRepeatNormalizedChart}
    (geometry : MountChartGeometry A) (δ : K) (b : Fin 5) :
    ((A.Zᶜ).image (mountRepeatAffine δ b)).card = 6 := by
  rw [Finset.card_image_of_injective _ (mountAffine_injective δ b)]
  exact geometry.1

private theorem mount_minor_row_card (δ : K) (b : Fin 5) :
    (({-1,1} : Finset K).image (mountRepeatAffine δ b)).card = 2 := by
  rw [Finset.card_image_of_injective _ (mountAffine_injective δ b)]
  decide

private theorem mount_major_col_card {A : OneRepeatNormalizedChart}
    (geometry : MountChartGeometry A) (c : K) (d : Fin 5) :
    (A.C.image (mountRepeatAffine c d)).card = 5 := by
  rw [Finset.card_image_of_injective _ (mountAffine_injective c d)]
  exact geometry.2.1

private theorem mount_minor_col_card {A : OneRepeatNormalizedChart}
    (geometry : MountChartGeometry A) (c : K) (d : Fin 5) :
    (A.N.image (mountRepeatAffine c d)).card = 3 := by
  rw [Finset.card_image_of_injective _ (mountAffine_injective c d)]
  exact geometry.2.2.1

private theorem mount_col_shared {A : OneRepeatNormalizedChart}
    (geometry : MountChartGeometry A) (c : K) (d : Fin 5) :
    A.C.image (mountRepeatAffine c d) ∩ A.N.image (mountRepeatAffine c d) =
      {mountRepeatAffine c d A.h} := by
  rw [← Finset.image_inter A.C A.N (mountAffine_injective c d),
    geometry.2.2.2.1,Finset.image_singleton]

private theorem mount_col_exclusive {A : OneRepeatNormalizedChart}
    (geometry : MountChartGeometry A) (c : K) (d : Fin 5) :
    (A.N.image (mountRepeatAffine c d)).erase (mountRepeatAffine c d A.h) =
      ({-1,1} : Finset K).image (mountRepeatAffine c d) := by
  rw [← mountAffine_image_erase,geometry.2.2.2.2.1]

/-- Recover literal parity/centers/gaps and the original normalized
chart on any table with the stated structural readback. -/
theorem mountOneRepeatChart_injOn_of (charts : Finset OneRepeatNormalizedChart)
    (geom : ∀ A ∈ charts, MountChartGeometry A) :
    Set.InjOn mountOneRepeatChart
      (↑(charts.product
        (Finset.univ : Finset OneRepeatMountParameters)) :
        Set (OneRepeatNormalizedChart × OneRepeatMountParameters)) := by
  classical
  rintro ⟨A,α,β,δ,c,b,d⟩ inA ⟨B,α',β',δ',c',b',d'⟩ inB same
  change (A,α,β,δ,c,b,d) ∈ charts.product
    (Finset.univ : Finset OneRepeatMountParameters) at inA
  change (B,α',β',δ',c',b',d') ∈ charts.product
    (Finset.univ : Finset OneRepeatMountParameters) at inB
  have yesA : A ∈ charts := (Finset.mem_product.mp inA).1
  have yesB : B ∈ charts := (Finset.mem_product.mp inB).1
  have ga := geom A yesA
  have gb := geom B yesB
  have row := congrArg Prod.fst same
  have col := congrArg Prod.snd same
  change mountRepeatLayers α ((A.Zᶜ).image (mountRepeatAffine δ b))
      (({-1,1} : Finset K).image (mountRepeatAffine δ b)) =
    mountRepeatLayers α' ((B.Zᶜ).image (mountRepeatAffine δ' b'))
      (({-1,1} : Finset K).image (mountRepeatAffine δ' b')) at row
  change mountRepeatLayers β (A.C.image (mountRepeatAffine c d))
      (A.N.image (mountRepeatAffine c d)) =
    mountRepeatLayers β' (B.C.image (mountRepeatAffine c' d'))
      (B.N.image (mountRepeatAffine c' d')) at col
  have ea : α = α' := mountLayers_same_orientation row (by
    rw [mount_major_row_card ga,mount_minor_row_card]
    decide)
  have eb : β = β' := mountLayers_same_orientation col (by
    rw [mount_major_col_card ga,mount_minor_col_card gb]
    decide)
  subst α'
  subst β'
  have short := congrArg (fun S => keys S (opp α)) row
  simp only [mountLayers_minor_read] at short
  obtain ⟨ed,eg⟩ := mountAffine_pair_eq δ δ' b b' short
  subst δ'
  subst b'
  have major := congrArg (fun S => keys S α) row
  simp only [mountLayers_major_read] at major
  have Zread : A.Z = B.Z := by
    have e := mountAffine_image_inj δ b major
    exact compl_injective e
  have Cread := congrArg (fun S => keys S β) col
  have Nread := congrArg (fun S => keys S (opp β)) col
  simp only [mountLayers_major_read] at Cread
  simp only [mountLayers_minor_read] at Nread
  have repeated :=
    congrArg₂ (fun S T : Finset K => S ∩ T) Cread Nread
  rw [mount_col_shared ga,mount_col_shared gb] at repeated
  have eh : mountRepeatAffine c d A.h = mountRepeatAffine c' d' B.h :=
    Finset.singleton_injective repeated
  have exclusive := congrArg₂ Finset.erase Nread eh
  rw [mount_col_exclusive ga,mount_col_exclusive gb] at exclusive
  obtain ⟨ec,eg⟩ := mountAffine_pair_eq c c' d d' exclusive
  subst c'
  subst d'
  have hRead : A.h = B.h := mountAffine_injective c d eh
  have Cnative : A.C = B.C := mountAffine_image_inj c d Cread
  have Nnative : A.N = B.N := mountAffine_image_inj c d Nread
  have Hread : A.H = B.H := by
    rw [ga.2.2.2.2.2,gb.2.2.2.2.2,Cnative,Nnative]
  have charts : A = B := by
    cases A
    cases B
    simp_all
  rw [charts]

/-- Original exact disjoint table specialization, type unchanged. -/
theorem mountOneRepeatChart_injOn :
    Set.InjOn mountOneRepeatChart
      (↑(normalizedOneRepeatAccepted.product
        (Finset.univ : Finset OneRepeatMountParameters)) :
        Set (OneRepeatNormalizedChart × OneRepeatMountParameters)) :=
  mountOneRepeatChart_injOn_of normalizedOneRepeatAccepted (fun _ yes => chart_geometry yes)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
