module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project134

private def p : Plan where
  transform := Matrix.of
    ![![43454,58195,95771,80286,91404,398,63921,15056],
      ![52523,68545,23685,19591,54612,12800,43675,43675],
      ![31541,77516,57751,64473,93082,54421,58944,58944],
      ![22469,95717,22775,35632,60875,82368,33442,82307],
      ![10314,95094,45795,46402,84494,31838,90599,39473],
      ![78706,29730,60344,29196,35872,63588,94324,94324],
      ![31957,52701,19459,81467,50820,75392,32266,32266],
      ![29010,22457,74384,42917,28796,79159,82784,33919]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![95538,18310,13824,64431,80550],
       ![85304,13100,47797,28087,19712],
       ![41930,7233,80268,26672,65853],
       ![11666,3590,15288,84142,87734],
       ![3863,81092,73320,66105,69455],
       ![61671,76656,69475,30535,76659]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 22 else
    if x = 47 then 23 else
    if x = 60 then 24 else
    if x = 67 then 25 else
    if x = 102 then 26 else
    if x = 115 then 27 else
    if x = 122 then 28 else
    if x = 149 then 29 else
    if x = 156 then 30 else
    if x = 175 then 31 else 0

private theorem full (x : Fin 11) : p.longOK 67 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 67 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 67 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 67 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 67 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 67 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 67 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 67 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 67 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 67 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 67 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 67 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 67 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 67 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 67 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 67 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 67 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 67 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 67 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 67 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 67 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 67 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 67 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 67 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 67 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 67 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 67 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 67 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 67 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 67 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 67 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 67 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 67 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 67 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 67 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 67 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 67 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 67 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 67 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 67 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 67 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 67 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 67 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 67 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 67)).det = 0) :
    Has 67 0 r := by
  refine p.certifies 67 0 full tail ?_ r zero
  intro b
  fin_cases b
  · exact b00
  · exact b01
  · exact b02
  · exact b03
  · exact b04
  · exact b05
  · exact b06
  · exact b07
  · exact b08
  · exact b09
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b28
  · exact b29
  · exact b30
  · exact b31
  · exact b32
  · exact b33
  · exact b34
  · exact b35
  · exact b36
  · exact b37
  · exact b38
  · exact b39
  · exact b40
  · exact b41

end Project134

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
