module

import ConductorDescent.Census24.ParentsThree000
import ConductorDescent.Census24.ParentsThree008
import ConductorDescent.Census24.ParentsThree016
import ConductorDescent.Census24.ParentsThree025
import ConductorDescent.Census24.ParentsThree033
import ConductorDescent.Census24.ParentsThree041
import ConductorDescent.Census24.ParentsThree049
import ConductorDescent.Census24.ParentsThree057
import ConductorDescent.Census24.ParentsThree065
public import ConductorDescent.Census24.ParentsThree073

/-!
# All active parents at three columns
-/

public section

namespace ConductorDescent.Census24

theorem parentsThree : Parents 3 six reductionData.1 0 74 :=
  parentsThree000.append <| parentsThree008.append <| parentsThree016.append <|
    parentsThree025.append <| parentsThree033.append <| parentsThree041.append <|
    parentsThree049.append <| parentsThree057.append <| parentsThree065.append <|
    parentsThree073

end ConductorDescent.Census24
