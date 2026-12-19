import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0249

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (622854144, 624951296]. -/
theorem ok :
    checkFast (trim 624951296 ps) 2376 8
      684835347290387245948 684836016831228817092 22264914940405 22264919436615 p0249
      687144822618206706508 687145493103898413169 22268610779669 22268615279975 = true := by decide +kernel

end Psi094.Billion.Chunks.C0249
