import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0214

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

theorem ok :
    checkFast (trim 551550976 ps) 2096 8
      604121874949217294293 604122511936476371197 22127049851324 22127054204174 p0214
      606432610983507583155 606433248881307079202 22131238470173 22131242827119 = true := by decide +kernel

end Psi094.Billion.Chunks.C0214
