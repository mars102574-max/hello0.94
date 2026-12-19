import Psi094.Range34.Closed03
import Psi094.Range34.Block04

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until4966055936 : Prefix 4966055936 5460237375949155728919 5460240260372534289742 24547572192961 24547585171988 :=
  to4966055936 until4831838208

theorem psiBoundOn_11_4966055936 : Buthe.PsiBoundOn 11 4966055936 := until4966055936 |>.2
#print axioms psiBoundOn_11_4966055936
end Psi094.Range34
