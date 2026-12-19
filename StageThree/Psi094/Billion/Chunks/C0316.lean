import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0316

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (763363328, 765460480]. -/
theorem ok :
    checkFast (trim 765460480 ps) 2912 8
      839318955865153083147 839319690376302289171 22488579358017 22488584128659 p0316
      841615317299211728386 841616052782393150054 22491595851119 22491600625857 = true := by decide +kernel

end Psi094.Billion.Chunks.C0316
