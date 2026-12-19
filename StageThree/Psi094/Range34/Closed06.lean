import Psi094.Range34.Closed05
import Psi094.Range34.Block06

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until5234491392 : Prefix 5234491392 5755377768057096007058 5755380817033888900537 24605454274010 24605467777325 :=
  to5234491392 until5100273664

theorem psiBoundOn_11_5234491392 : Buthe.PsiBoundOn 11 5234491392 := until5234491392 |>.2
#print axioms psiBoundOn_11_5234491392
end Psi094.Range34
