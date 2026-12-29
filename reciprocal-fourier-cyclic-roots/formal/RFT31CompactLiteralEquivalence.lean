module

public import RFT31CompactLiteralData
public import RFT31OriginalLiteralRosterData
import RFT31CompactRowLink001_008
import RFT31CompactRowLink009_016
import RFT31CompactRowLink017_024
import RFT31CompactRowLink025_032
import RFT31CompactRowLink033_040
import RFT31CompactRowLink041_048
import RFT31CompactRowLink049_056
import RFT31CompactRowLink057_064
import RFT31CompactRowLink065_072
import RFT31CompactRowLink073_080
import RFT31CompactRowLink081_088
import RFT31CompactRowLink089_096
import RFT31CompactRowLink097_104
import RFT31CompactRowLink105_112
import RFT31CompactRowLink113_120
import RFT31CompactRowLink121_128
import RFT31CompactRowLink129_136
import RFT31CompactRowLink137_144
import RFT31CompactRowLink145_152
import RFT31CompactRowLink153_155

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

open RFT31.OriginalTernaryPremises.LiteralRoster (roster)

private theorem decode_empty :
    decodePacked ∘ (Matrix.vecEmpty : Fin 0 → PackedRow) =
      (Matrix.vecEmpty : Fin 0 → Row) := by
  funext i
  exact Fin.elim0 i

/-- The compact Challenge data and the typed original roster agree at every physical row. -/
theorem compact_roster_eq : compactRoster = roster := by
  change decodePacked ∘ packedRoster = roster
  simp only [packedRoster, roster, Matrix.vecCons, Fin.comp_cons, decode_empty,
    checked001, checked002, checked003, checked004, checked005, checked006, checked007,
    checked008, checked009, checked010, checked011, checked012, checked013, checked014,
    checked015, checked016, checked017, checked018, checked019, checked020, checked021,
    checked022, checked023, checked024, checked025, checked026, checked027, checked028,
    checked029, checked030, checked031, checked032, checked033, checked034, checked035,
    checked036, checked037, checked038, checked039, checked040, checked041, checked042,
    checked043, checked044, checked045, checked046, checked047, checked048, checked049,
    checked050, checked051, checked052, checked053, checked054, checked055, checked056,
    checked057, checked058, checked059, checked060, checked061, checked062, checked063,
    checked064, checked065, checked066, checked067, checked068, checked069, checked070,
    checked071, checked072, checked073, checked074, checked075, checked076, checked077,
    checked078, checked079, checked080, checked081, checked082, checked083, checked084,
    checked085, checked086, checked087, checked088, checked089, checked090, checked091,
    checked092, checked093, checked094, checked095, checked096, checked097, checked098,
    checked099, checked100, checked101, checked102, checked103, checked104, checked105,
    checked106, checked107, checked108, checked109, checked110, checked111, checked112,
    checked113, checked114, checked115, checked116, checked117, checked118, checked119,
    checked120, checked121, checked122, checked123, checked124, checked125, checked126,
    checked127, checked128, checked129, checked130, checked131, checked132, checked133,
    checked134, checked135, checked136, checked137, checked138, checked139, checked140,
    checked141, checked142, checked143, checked144, checked145, checked146, checked147,
    checked148, checked149, checked150, checked151, checked152, checked153, checked154,
    checked155]

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
