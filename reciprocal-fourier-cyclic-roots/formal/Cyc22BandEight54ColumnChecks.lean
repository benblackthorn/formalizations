module

public import Cyc22BandEight54ScalarChecks
import Cyc22BandEight54ColumnCheck00
import Cyc22BandEight54ColumnCheck01
import Cyc22BandEight54ColumnCheck02
import Cyc22BandEight54ColumnCheck03
import Cyc22BandEight54ColumnCheck04
import Cyc22BandEight54ColumnCheck05
import Cyc22BandEight54ColumnCheck06
import Cyc22BandEight54ColumnCheck07

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

theorem columns_checked : ∀ c, ScoreGuard c := by
  intro c
  fin_cases c
  · exact score_00
  · exact score_01
  · exact score_02
  · exact score_03
  · exact score_04
  · exact score_05
  · exact score_06
  · exact score_07
  · exact score_08
  · exact score_09
  · exact score_10
  · exact score_11
  · exact score_12
  · exact score_13
  · exact score_14
  · exact score_15
  · exact score_16
  · exact score_17
  · exact score_18
  · exact score_19
  · exact score_20
  · exact score_21
  · exact score_22
  · exact score_23
  · exact score_24
  · exact score_25
  · exact score_26
  · exact score_27
  · exact score_28
  · exact score_29
  · exact score_30
  · exact score_31
  · exact score_32
  · exact score_33
  · exact score_34
  · exact score_35
  · exact score_36
  · exact score_37
  · exact score_38
  · exact score_39
  · exact score_40
  · exact score_41
  · exact score_42
  · exact score_43
  · exact score_44
  · exact score_45
  · exact score_46
  · exact score_47
  · exact score_48
  · exact score_49
  · exact score_50
  · exact score_51
  · exact score_52
  · exact score_53
  · exact score_54
  · exact score_55
  · exact score_56
  · exact score_57
  · exact score_58
  · exact score_59
  · exact score_60
  · exact score_61
  · exact score_62
  · exact score_63
  · exact score_64
  · exact score_65
  · exact score_66
  · exact score_67
  · exact score_68
  · exact score_69
  · exact score_70
  · exact score_71
  · exact score_72
  · exact score_73
  · exact score_74
  · exact score_75
  · exact score_76
  · exact score_77
  · exact score_78
  · exact score_79
  · exact score_80
  · exact score_81
  · exact score_82
  · exact score_83
  · exact score_84
  · exact score_85
  · exact score_86
  · exact score_87
  · exact score_88
  · exact score_89
  · exact score_90
  · exact score_91
  · exact score_92
  · exact score_93
  · exact score_94
  · exact score_95

theorem columns_valid (c : Fin 96) : (P c).card = 4 ∧ (N c).card = 4 ∧
    (∑ y ∈ P c,y) = 0 ∧ (∑ y ∈ N c,y) = 0 ∧ (P c ∩ N c).card ≤ 2 := by
  obtain ⟨p,n,a,b,v,_⟩ := columns_checked c
  exact ⟨p,n,a,b,v⟩

theorem column_injective : Function.Injective columnScaled :=
  col_injective columns_checked

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
