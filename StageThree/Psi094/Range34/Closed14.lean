import Psi094.Range34.Closed13
import Psi094.Range34.Block14

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until6308233216 : Prefix 6308233216 6936012200818103611254 6936015964934207085313 24810606427581 24810622028048 :=
  to6308233216 until6174015488

theorem psiBoundOn_11_6308233216 : Buthe.PsiBoundOn 11 6308233216 := until6308233216 |>.2
#print axioms psiBoundOn_11_6308233216
end Psi094.Range34
