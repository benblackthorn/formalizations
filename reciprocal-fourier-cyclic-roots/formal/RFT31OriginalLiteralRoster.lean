module

public import RFT31OriginalRow001
public import RFT31OriginalRow002
public import RFT31OriginalRow003
public import RFT31OriginalRow004
public import RFT31OriginalRow005
public import RFT31OriginalRow006
public import RFT31OriginalRow007
public import RFT31OriginalRow008
public import RFT31OriginalRow009
public import RFT31OriginalRow010
public import RFT31OriginalRow011
public import RFT31OriginalRow012
public import RFT31OriginalRow013
public import RFT31OriginalRow014
public import RFT31OriginalRow015
public import RFT31OriginalRow016
public import RFT31OriginalRow017
public import RFT31OriginalRow018
public import RFT31OriginalRow019
public import RFT31OriginalRow020
public import RFT31OriginalRow021
public import RFT31OriginalRow022
public import RFT31OriginalRow023
public import RFT31OriginalRow024
public import RFT31OriginalRow025
public import RFT31OriginalRow026
public import RFT31OriginalRow027
public import RFT31OriginalRow028
public import RFT31OriginalRow029
public import RFT31OriginalRow030
public import RFT31OriginalRow031
public import RFT31OriginalRow032
public import RFT31OriginalRow033
public import RFT31OriginalRow034
public import RFT31OriginalRow035
public import RFT31OriginalRow036
public import RFT31OriginalRow037
public import RFT31OriginalRow038
public import RFT31OriginalRow039
public import RFT31OriginalRow040
public import RFT31OriginalRow041
public import RFT31OriginalRow042
public import RFT31OriginalRow043
public import RFT31OriginalRow044
public import RFT31OriginalRow045
public import RFT31OriginalRow046
public import RFT31OriginalRow047
public import RFT31OriginalRow048
public import RFT31OriginalRow049
public import RFT31OriginalRow050
public import RFT31OriginalRow051
public import RFT31OriginalRow052
public import RFT31OriginalRow053
public import RFT31OriginalRow054
public import RFT31OriginalRow055
public import RFT31OriginalRow056
public import RFT31OriginalRow057
public import RFT31OriginalRow058
public import RFT31OriginalRow059
public import RFT31OriginalRow060
public import RFT31OriginalRow061
public import RFT31OriginalRow062
public import RFT31OriginalRow063
public import RFT31OriginalRow064
public import RFT31OriginalRow065
public import RFT31OriginalRow066
public import RFT31OriginalRow067
public import RFT31OriginalRow068
public import RFT31OriginalRow069
public import RFT31OriginalRow070
public import RFT31OriginalRow071
public import RFT31OriginalRow072
public import RFT31OriginalRow073
public import RFT31OriginalRow074
public import RFT31OriginalRow075
public import RFT31OriginalRow076
public import RFT31OriginalRow077
public import RFT31OriginalRow078
public import RFT31OriginalRow079
public import RFT31OriginalRow080
public import RFT31OriginalRow081
public import RFT31OriginalRow082
public import RFT31OriginalRow083
public import RFT31OriginalRow084
public import RFT31OriginalRow085
public import RFT31OriginalRow086
public import RFT31OriginalRow087
public import RFT31OriginalRow088
public import RFT31OriginalRow089
public import RFT31OriginalRow090
public import RFT31OriginalRow091
public import RFT31OriginalRow092
public import RFT31OriginalRow093
public import RFT31OriginalRow094
public import RFT31OriginalRow095
public import RFT31OriginalRow096
public import RFT31OriginalRow097
public import RFT31OriginalRow098
public import RFT31OriginalRow099
public import RFT31OriginalRow100
public import RFT31OriginalRow101
public import RFT31OriginalRow102
public import RFT31OriginalRow103
public import RFT31OriginalRow104
public import RFT31OriginalRow105
public import RFT31OriginalRow106
public import RFT31OriginalRow107
public import RFT31OriginalRow108
public import RFT31OriginalRow109
public import RFT31OriginalRow110
public import RFT31OriginalRow111
public import RFT31OriginalRow112
public import RFT31OriginalRow113
public import RFT31OriginalRow114
public import RFT31OriginalRow115
public import RFT31OriginalRow116
public import RFT31OriginalRow117
public import RFT31OriginalRow118
public import RFT31OriginalRow119
public import RFT31OriginalRow120
public import RFT31OriginalRow121
public import RFT31OriginalRow122
public import RFT31OriginalRow123
public import RFT31OriginalRow124
public import RFT31OriginalRow125
public import RFT31OriginalRow126
public import RFT31OriginalRow127
public import RFT31OriginalRow128
public import RFT31OriginalRow129
public import RFT31OriginalRow130
public import RFT31OriginalRow131
public import RFT31OriginalRow132
public import RFT31OriginalRow133
public import RFT31OriginalRow134
public import RFT31OriginalRow135
public import RFT31OriginalRow136
public import RFT31OriginalRow137
public import RFT31OriginalRow138
public import RFT31OriginalRow139
public import RFT31OriginalRow140
public import RFT31OriginalRow141
public import RFT31OriginalRow142
public import RFT31OriginalRow143
public import RFT31OriginalRow144
public import RFT31OriginalRow145
public import RFT31OriginalRow146
public import RFT31OriginalRow147
public import RFT31OriginalRow148
public import RFT31OriginalRow149
public import RFT31OriginalRow150
public import RFT31OriginalRow151
public import RFT31OriginalRow152
public import RFT31OriginalRow153
public import RFT31OriginalRow154
public import RFT31OriginalRow155
public import RFT31OriginalLiteralRosterData
public import Mathlib.Data.Fin.VecNotation

public section

namespace RFT31.OriginalTernaryPremises.LiteralRoster

/-- This pairs a literal datum with its own lag checks, never a substituted row. -/
abbrev CheckedRow := {r : Row // Checks r}

/-- Original physical TSV order, with independent literal A/B in each module. -/
@[expose] def indexed : Fin 155 → CheckedRow := ![
  ⟨Row001.row, Row001.checks⟩,
  ⟨Row002.row, Row002.checks⟩,
  ⟨Row003.row, Row003.checks⟩,
  ⟨Row004.row, Row004.checks⟩,
  ⟨Row005.row, Row005.checks⟩,
  ⟨Row006.row, Row006.checks⟩,
  ⟨Row007.row, Row007.checks⟩,
  ⟨Row008.row, Row008.checks⟩,
  ⟨Row009.row, Row009.checks⟩,
  ⟨Row010.row, Row010.checks⟩,
  ⟨Row011.row, Row011.checks⟩,
  ⟨Row012.row, Row012.checks⟩,
  ⟨Row013.row, Row013.checks⟩,
  ⟨Row014.row, Row014.checks⟩,
  ⟨Row015.row, Row015.checks⟩,
  ⟨Row016.row, Row016.checks⟩,
  ⟨Row017.row, Row017.checks⟩,
  ⟨Row018.row, Row018.checks⟩,
  ⟨Row019.row, Row019.checks⟩,
  ⟨Row020.row, Row020.checks⟩,
  ⟨Row021.row, Row021.checks⟩,
  ⟨Row022.row, Row022.checks⟩,
  ⟨Row023.row, Row023.checks⟩,
  ⟨Row024.row, Row024.checks⟩,
  ⟨Row025.row, Row025.checks⟩,
  ⟨Row026.row, Row026.checks⟩,
  ⟨Row027.row, Row027.checks⟩,
  ⟨Row028.row, Row028.checks⟩,
  ⟨Row029.row, Row029.checks⟩,
  ⟨Row030.row, Row030.checks⟩,
  ⟨Row031.row, Row031.checks⟩,
  ⟨Row032.row, Row032.checks⟩,
  ⟨Row033.row, Row033.checks⟩,
  ⟨Row034.row, Row034.checks⟩,
  ⟨Row035.row, Row035.checks⟩,
  ⟨Row036.row, Row036.checks⟩,
  ⟨Row037.row, Row037.checks⟩,
  ⟨Row038.row, Row038.checks⟩,
  ⟨Row039.row, Row039.checks⟩,
  ⟨Row040.row, Row040.checks⟩,
  ⟨Row041.row, Row041.checks⟩,
  ⟨Row042.row, Row042.checks⟩,
  ⟨Row043.row, Row043.checks⟩,
  ⟨Row044.row, Row044.checks⟩,
  ⟨Row045.row, Row045.checks⟩,
  ⟨Row046.row, Row046.checks⟩,
  ⟨Row047.row, Row047.checks⟩,
  ⟨Row048.row, Row048.checks⟩,
  ⟨Row049.row, Row049.checks⟩,
  ⟨Row050.row, Row050.checks⟩,
  ⟨Row051.row, Row051.checks⟩,
  ⟨Row052.row, Row052.checks⟩,
  ⟨Row053.row, Row053.checks⟩,
  ⟨Row054.row, Row054.checks⟩,
  ⟨Row055.row, Row055.checks⟩,
  ⟨Row056.row, Row056.checks⟩,
  ⟨Row057.row, Row057.checks⟩,
  ⟨Row058.row, Row058.checks⟩,
  ⟨Row059.row, Row059.checks⟩,
  ⟨Row060.row, Row060.checks⟩,
  ⟨Row061.row, Row061.checks⟩,
  ⟨Row062.row, Row062.checks⟩,
  ⟨Row063.row, Row063.checks⟩,
  ⟨Row064.row, Row064.checks⟩,
  ⟨Row065.row, Row065.checks⟩,
  ⟨Row066.row, Row066.checks⟩,
  ⟨Row067.row, Row067.checks⟩,
  ⟨Row068.row, Row068.checks⟩,
  ⟨Row069.row, Row069.checks⟩,
  ⟨Row070.row, Row070.checks⟩,
  ⟨Row071.row, Row071.checks⟩,
  ⟨Row072.row, Row072.checks⟩,
  ⟨Row073.row, Row073.checks⟩,
  ⟨Row074.row, Row074.checks⟩,
  ⟨Row075.row, Row075.checks⟩,
  ⟨Row076.row, Row076.checks⟩,
  ⟨Row077.row, Row077.checks⟩,
  ⟨Row078.row, Row078.checks⟩,
  ⟨Row079.row, Row079.checks⟩,
  ⟨Row080.row, Row080.checks⟩,
  ⟨Row081.row, Row081.checks⟩,
  ⟨Row082.row, Row082.checks⟩,
  ⟨Row083.row, Row083.checks⟩,
  ⟨Row084.row, Row084.checks⟩,
  ⟨Row085.row, Row085.checks⟩,
  ⟨Row086.row, Row086.checks⟩,
  ⟨Row087.row, Row087.checks⟩,
  ⟨Row088.row, Row088.checks⟩,
  ⟨Row089.row, Row089.checks⟩,
  ⟨Row090.row, Row090.checks⟩,
  ⟨Row091.row, Row091.checks⟩,
  ⟨Row092.row, Row092.checks⟩,
  ⟨Row093.row, Row093.checks⟩,
  ⟨Row094.row, Row094.checks⟩,
  ⟨Row095.row, Row095.checks⟩,
  ⟨Row096.row, Row096.checks⟩,
  ⟨Row097.row, Row097.checks⟩,
  ⟨Row098.row, Row098.checks⟩,
  ⟨Row099.row, Row099.checks⟩,
  ⟨Row100.row, Row100.checks⟩,
  ⟨Row101.row, Row101.checks⟩,
  ⟨Row102.row, Row102.checks⟩,
  ⟨Row103.row, Row103.checks⟩,
  ⟨Row104.row, Row104.checks⟩,
  ⟨Row105.row, Row105.checks⟩,
  ⟨Row106.row, Row106.checks⟩,
  ⟨Row107.row, Row107.checks⟩,
  ⟨Row108.row, Row108.checks⟩,
  ⟨Row109.row, Row109.checks⟩,
  ⟨Row110.row, Row110.checks⟩,
  ⟨Row111.row, Row111.checks⟩,
  ⟨Row112.row, Row112.checks⟩,
  ⟨Row113.row, Row113.checks⟩,
  ⟨Row114.row, Row114.checks⟩,
  ⟨Row115.row, Row115.checks⟩,
  ⟨Row116.row, Row116.checks⟩,
  ⟨Row117.row, Row117.checks⟩,
  ⟨Row118.row, Row118.checks⟩,
  ⟨Row119.row, Row119.checks⟩,
  ⟨Row120.row, Row120.checks⟩,
  ⟨Row121.row, Row121.checks⟩,
  ⟨Row122.row, Row122.checks⟩,
  ⟨Row123.row, Row123.checks⟩,
  ⟨Row124.row, Row124.checks⟩,
  ⟨Row125.row, Row125.checks⟩,
  ⟨Row126.row, Row126.checks⟩,
  ⟨Row127.row, Row127.checks⟩,
  ⟨Row128.row, Row128.checks⟩,
  ⟨Row129.row, Row129.checks⟩,
  ⟨Row130.row, Row130.checks⟩,
  ⟨Row131.row, Row131.checks⟩,
  ⟨Row132.row, Row132.checks⟩,
  ⟨Row133.row, Row133.checks⟩,
  ⟨Row134.row, Row134.checks⟩,
  ⟨Row135.row, Row135.checks⟩,
  ⟨Row136.row, Row136.checks⟩,
  ⟨Row137.row, Row137.checks⟩,
  ⟨Row138.row, Row138.checks⟩,
  ⟨Row139.row, Row139.checks⟩,
  ⟨Row140.row, Row140.checks⟩,
  ⟨Row141.row, Row141.checks⟩,
  ⟨Row142.row, Row142.checks⟩,
  ⟨Row143.row, Row143.checks⟩,
  ⟨Row144.row, Row144.checks⟩,
  ⟨Row145.row, Row145.checks⟩,
  ⟨Row146.row, Row146.checks⟩,
  ⟨Row147.row, Row147.checks⟩,
  ⟨Row148.row, Row148.checks⟩,
  ⟨Row149.row, Row149.checks⟩,
  ⟨Row150.row, Row150.checks⟩,
  ⟨Row151.row, Row151.checks⟩,
  ⟨Row152.row, Row152.checks⟩,
  ⟨Row153.row, Row153.checks⟩,
  ⟨Row154.row, Row154.checks⟩,
  ⟨Row155.row, Row155.checks⟩
]

private theorem value_empty :
    (Subtype.val : CheckedRow → Row) ∘ (Matrix.vecEmpty : Fin 0 → CheckedRow) =
      (Matrix.vecEmpty : Fin 0 → Row) := by
  funext i
  exact Fin.elim0 i

private theorem indexed_values :
    (Subtype.val : CheckedRow → Row) ∘ indexed = roster := by
  simp only [indexed, roster, Matrix.vecCons, Fin.comp_cons, value_empty]

theorem roster_checks (i : Fin 155) : Checks (roster i) := by
  have hv : (indexed i).val = roster i := congrFun indexed_values i
  rw [← hv]
  exact (indexed i).property

end RFT31.OriginalTernaryPremises.LiteralRoster
