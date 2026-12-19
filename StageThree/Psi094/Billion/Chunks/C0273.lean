import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0273

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (673185792, 675282944]. -/
theorem ok :
    checkFast (trim 675282944 ps) 2568 8
      740181868611967123700 740182560783458123131 22350356823057 22350361417571 p0273
      742483680522792179800 742484373679062866192 22353776766186 22353781364796 = true := by decide +kernel

end Psi094.Billion.Chunks.C0273
