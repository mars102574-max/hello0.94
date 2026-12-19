import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0250

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (624951296, 627048448]. -/
theorem ok :
    checkFast (trim 627048448 ps) 2384 8
      687144822618206706508 687145493103898413169 22268610779669 22268615279975 p0250
      689447877083306252822 689448548491781430205 22272294237496 22272298741898 = true := by decide +kernel

end Psi094.Billion.Chunks.C0250
