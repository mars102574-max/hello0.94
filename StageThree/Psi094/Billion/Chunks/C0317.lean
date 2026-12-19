import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0317

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (765460480, 767557632]. -/
theorem ok :
    checkFast (trim 767557632 ps) 2920 8
      841615317299211728386 841616052782393150054 22491595851119 22491600625857 p0317
      843921478524398813315 843922215110184095513 22494604091126 22494608869960 = true := by decide +kernel

end Psi094.Billion.Chunks.C0317
