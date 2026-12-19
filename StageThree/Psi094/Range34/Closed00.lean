import Psi094.Range32.Prefix47
import Psi094.Billion.EndToEnd
import Psi094.Range34.Block00

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until4429185024 : Prefix 4429185024 4869950455970552362503 4869953028264160086752 24421777309380 24421789239831 :=
  to4429185024 (Psi094.Range32.until4294967296 Psi094.Billion.until1073741824)

theorem psiBoundOn_11_4429185024 : Buthe.PsiBoundOn 11 4429185024 := until4429185024 |>.2
#print axioms psiBoundOn_11_4429185024
end Psi094.Range34
