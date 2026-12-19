import Psi094.Range34.Closed12
import Psi094.Range34.Block13

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until6174015488 : Prefix 6174015488 6788418712032404879096 6788422381782396628054 24786960264822 24786975603145 :=
  to6174015488 until6039797760

theorem psiBoundOn_11_6174015488 : Buthe.PsiBoundOn 11 6174015488 := until6174015488 |>.2
#print axioms psiBoundOn_11_6174015488
end Psi094.Range34
