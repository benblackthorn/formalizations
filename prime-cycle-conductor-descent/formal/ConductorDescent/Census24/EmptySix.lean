module

import ConductorDescent.Census24.EmptySix000
import ConductorDescent.Census24.EmptySix004
import ConductorDescent.Census24.EmptySix008
import ConductorDescent.Census24.EmptySix012
import ConductorDescent.Census24.EmptySix016
import ConductorDescent.Census24.EmptySix020
import ConductorDescent.Census24.EmptySix024
import ConductorDescent.Census24.EmptySix028
import ConductorDescent.Census24.EmptySix032
import ConductorDescent.Census24.EmptySix036
import ConductorDescent.Census24.EmptySix040
import ConductorDescent.Census24.EmptySix044
import ConductorDescent.Census24.EmptySix048
import ConductorDescent.Census24.EmptySix052
import ConductorDescent.Census24.EmptySix056
import ConductorDescent.Census24.EmptySix060
import ConductorDescent.Census24.EmptySix064
import ConductorDescent.Census24.EmptySix068
public import ConductorDescent.Census24.EmptySix072

/-!
# All empty windows at six columns
-/

public section

namespace ConductorDescent.Census24

theorem emptySix : Empty 6 six 0 76 :=
  emptySix000.append <| emptySix004.append <| emptySix008.append <|
    emptySix012.append <| emptySix016.append <| emptySix020.append <|
    emptySix024.append <| emptySix028.append <| emptySix032.append <|
    emptySix036.append <| emptySix040.append <| emptySix044.append <|
    emptySix048.append <| emptySix052.append <| emptySix056.append <|
    emptySix060.append <| emptySix064.append <| emptySix068.append <|
    emptySix072

end ConductorDescent.Census24
