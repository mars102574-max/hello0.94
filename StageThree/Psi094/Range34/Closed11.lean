import Psi094.Range34.Closed10
import Psi094.Range34.Block11

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until5905580032 : Prefix 5905580032 6493246278747791782315 6493249763990643970652 24738085354431 24738100168466 :=
  to5905580032 until5771362304

theorem psiBoundOn_11_5905580032 : Buthe.PsiBoundOn 11 5905580032 := until5905580032 |>.2
#print axioms psiBoundOn_11_5905580032
end Psi094.Range34
