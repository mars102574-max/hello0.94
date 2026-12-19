import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0248

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (620756992, 622854144]. -/
theorem ok :
    checkFast (trim 622854144 ps) 2368 8
      682531821967497178874 682532490566867605895 22261206636175 22261211128289 p0248
      684835347290387245948 684836016831228817092 22264914940405 22264919436615 = true := by decide +kernel

end Psi094.Billion.Chunks.C0248
