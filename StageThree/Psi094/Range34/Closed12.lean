import Psi094.Range34.Closed11
import Psi094.Range34.Block12

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until6039797760 : Prefix 6039797760 6640821637248683863351 6640825213968871075314 24762794361125 24762809437304 :=
  to6039797760 until5905580032

theorem psiBoundOn_11_6039797760 : Buthe.PsiBoundOn 11 6039797760 := until6039797760 |>.2
#print axioms psiBoundOn_11_6039797760

theorem psiBoundOn_11_6000000000 : Buthe.PsiBoundOn 11 6000000000 :=
  psiBoundOn_mono (by norm_num) (by norm_num) psiBoundOn_11_6039797760
#print axioms psiBoundOn_11_6000000000
end Psi094.Range34
