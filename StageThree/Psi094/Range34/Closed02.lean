import Psi094.Range34.Closed01
import Psi094.Range34.Block02

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until4697620480 : Prefix 4697620480 5165098951895781714856 5165101677468788912510 24486472810190 24486485264929 :=
  to4697620480 until4563402752

theorem psiBoundOn_11_4697620480 : Buthe.PsiBoundOn 11 4697620480 := until4697620480 |>.2
#print axioms psiBoundOn_11_4697620480
end Psi094.Range34
