import Psi094.Range34.Closed00
import Psi094.Range34.Block01

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until4563402752 : Prefix 4563402752 5017513315803064226174 5017515963990123900602 24454600833122 24454613025717 :=
  to4563402752 until4429185024

theorem psiBoundOn_11_4563402752 : Buthe.PsiBoundOn 11 4563402752 := until4563402752 |>.2
#print axioms psiBoundOn_11_4563402752
end Psi094.Range34
