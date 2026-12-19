import Psi094.Range34.Closed08
import Psi094.Range34.Block09

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until5637144576 : Prefix 5637144576 6198108469387648030850 6198111775810483948557 24686936374963 24686950664710 :=
  to5637144576 until5502926848

theorem psiBoundOn_11_5637144576 : Buthe.PsiBoundOn 11 5637144576 := until5637144576 |>.2
#print axioms psiBoundOn_11_5637144576
end Psi094.Range34
