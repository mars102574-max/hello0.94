import Psi094.Range34.Closed07
import Psi094.Range34.Block08

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until5502926848 : Prefix 5502926848 6050514084477925467589 6050517303692938269839 24660440995769 24660455023372 :=
  to5502926848 until5368709120

theorem psiBoundOn_11_5502926848 : Buthe.PsiBoundOn 11 5502926848 := until5502926848 |>.2
#print axioms psiBoundOn_11_5502926848
end Psi094.Range34
