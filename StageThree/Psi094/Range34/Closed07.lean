import Psi094.Range34.Closed06
import Psi094.Range34.Block07

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until5368709120 : Prefix 5368709120 5902948945962477350779 5902952079348021792499 24633291339823 24633305105282 :=
  to5368709120 until5234491392

theorem psiBoundOn_11_5368709120 : Buthe.PsiBoundOn 11 5368709120 := until5368709120 |>.2
#print axioms psiBoundOn_11_5368709120
end Psi094.Range34
