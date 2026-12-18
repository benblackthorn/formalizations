module

import ConductorDescent.Census24.EmptyTwelve000
import ConductorDescent.Census24.EmptyTwelve004
import ConductorDescent.Census24.EmptyTwelve008
public import ConductorDescent.Census24.EmptyTwelve012

/-!
# All empty windows at twelve columns
-/

public section

namespace ConductorDescent.Census24

theorem emptyTwelve : Empty 12 twelve 0 14 :=
  ((emptyTwelve000.append emptyTwelve004).append emptyTwelve008).append emptyTwelve012

end ConductorDescent.Census24
