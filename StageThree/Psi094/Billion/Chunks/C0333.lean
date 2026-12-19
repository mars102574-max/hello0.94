import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0333

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (799014912, 801112064]. -/
theorem ok :
    checkFast (trim 801112064 ps) 3048 8
      878531463246030606128 878532215517727453671 22538767094294 22538771934568 p0333
      880830372857462341687 880831126292690996319 22541649169037 22541654013407 = true := by decide +kernel

end Psi094.Billion.Chunks.C0333
