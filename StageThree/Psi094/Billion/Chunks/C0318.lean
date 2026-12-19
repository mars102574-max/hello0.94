import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0318

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (767557632, 769654784]. -/
theorem ok :
    checkFast (trim 769654784 ps) 2928 8
      843921478524398813315 843922215110184095513 22494604091126 22494608869960 p0318
      846231524619583197862 846232262187205344072 22497604123079 22497608906009 = true := by decide +kernel

end Psi094.Billion.Chunks.C0318
