import Psi094.Range34.Closed02
import Psi094.Range34.Block03

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until4831838208 : Prefix 4831838208 5312664095343345578963 5312666899562873332668 24517446859783 24517459576666 :=
  to4831838208 until4697620480

theorem psiBoundOn_11_4831838208 : Buthe.PsiBoundOn 11 4831838208 := until4831838208 |>.2
#print axioms psiBoundOn_11_4831838208
end Psi094.Range34
