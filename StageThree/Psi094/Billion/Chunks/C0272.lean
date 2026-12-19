import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0272

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (671088640, 673185792]. -/
theorem ok :
    checkFast (trim 673185792 ps) 2560 8
      737875913252338152148 737876604414282616037 22346926209225 22346930799643 p0272
      740181868611967123700 740182560783458123131 22350356823057 22350361417571 = true := by decide +kernel

end Psi094.Billion.Chunks.C0272
