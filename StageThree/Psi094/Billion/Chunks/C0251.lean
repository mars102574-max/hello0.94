import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0251

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (627048448, 629145600]. -/
theorem ok :
    checkFast (trim 629145600 ps) 2392 8
      689447877083306252822 689448548491781430205 22272294237496 22272298741898 p0251
      691759018219460749769 691759690510829579559 22275965396570 22275969905068 = true := by decide +kernel

end Psi094.Billion.Chunks.C0251
