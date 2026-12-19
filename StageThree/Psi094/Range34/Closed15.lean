import Psi094.Range34.Closed14
import Psi094.Range34.Block15

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until6442450944 : Prefix 6442450944 7083531624928345129657 7083535484687698390340 24833754735733 24833770598344 :=
  to6442450944 until6308233216

theorem psiBoundOn_11_6442450944 : Buthe.PsiBoundOn 11 6442450944 := until6442450944 |>.2
#print axioms psiBoundOn_11_6442450944
end Psi094.Range34
