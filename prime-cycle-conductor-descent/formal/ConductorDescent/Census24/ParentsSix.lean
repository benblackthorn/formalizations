module

import ConductorDescent.Census24.ParentsSix000
import ConductorDescent.Census24.ParentsSix007
import ConductorDescent.Census24.ParentsSix017
import ConductorDescent.Census24.ParentsSix024
import ConductorDescent.Census24.ParentsSix034
import ConductorDescent.Census24.ParentsSix042
import ConductorDescent.Census24.ParentsSix053
import ConductorDescent.Census24.ParentsSix063
import ConductorDescent.Census24.ParentsSix073
import ConductorDescent.Census24.ParentsSix085
import ConductorDescent.Census24.ParentsSix097
import ConductorDescent.Census24.ParentsSix109
import ConductorDescent.Census24.ParentsSix119
import ConductorDescent.Census24.ParentsSix129
import ConductorDescent.Census24.ParentsSix140
public import ConductorDescent.Census24.ParentsSix148

/-!
# All active parents at six columns
-/

public section

namespace ConductorDescent.Census24

theorem parentsSix : Parents 6 twelve six.1 0 149 :=
  parentsSix000.append <| parentsSix007.append <| parentsSix017.append <|
    parentsSix024.append <| parentsSix034.append <| parentsSix042.append <|
    parentsSix053.append <| parentsSix063.append <| parentsSix073.append <|
    parentsSix085.append <| parentsSix097.append <| parentsSix109.append <|
    parentsSix119.append <| parentsSix129.append <| parentsSix140.append <|
    parentsSix148

end ConductorDescent.Census24
