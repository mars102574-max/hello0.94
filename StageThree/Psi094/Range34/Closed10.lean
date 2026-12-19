import Psi094.Range34.Closed09
import Psi094.Range34.Block10

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until5771362304 : Prefix 5771362304 6345696724107039687726 6345700119321031070873 24712808271241 24712822823132 :=
  to5771362304 until5637144576

theorem psiBoundOn_11_5771362304 : Buthe.PsiBoundOn 11 5771362304 := until5771362304 |>.2
#print axioms psiBoundOn_11_5771362304
end Psi094.Range34
