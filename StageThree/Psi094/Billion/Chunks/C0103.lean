import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0103

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (316669952, 318767104]. -/
theorem ok :
    checkFast (trim 318767104 ps) 1208 8
      348185561245379766322 348186085747413764770 21521148068763 21521151966957 p0103
      350489591141814826931 350490116823452643506 21528405595914 21528409498204 = true := by decide +kernel

end Psi094.Billion.Chunks.C0103
