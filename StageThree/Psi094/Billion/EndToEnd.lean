import Psi094.Billion.Prefix28

namespace Psi094.Billion
open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion.Data
set_option maxRecDepth 262144
set_option maxHeartbeats 500000

/-- The unconditional bound for all real inputs from just above 11 to one billion. -/
theorem psiBoundOn_11_1000000000 : Buthe.PsiBoundOn 11 1000000000 :=
  psiBoundOn_mono (by norm_num) (by norm_num) psiBoundOn_11_1073741824

#print axioms psiBoundOn_11_1000000000
#print axioms psiBoundOn_11_1073741824
end Psi094.Billion
