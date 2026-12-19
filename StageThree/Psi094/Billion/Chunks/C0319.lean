import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0319

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (769654784, 771751936]. -/
theorem ok :
    checkFast (trim 771751936 ps) 2936 8
      846231524619583197862 846232262187205344072 22497604123079 22497608906009 p0319
      848540078246489827730 848540817052175914541 22500595991640 22500600778666 = true := by decide +kernel

end Psi094.Billion.Chunks.C0319
