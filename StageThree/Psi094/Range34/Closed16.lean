import Psi094.Range34.Closed15
import Psi094.Range34.Block16

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until6576668672 : Prefix 6576668672 7231126250716146471433 7231130208110841529791 24856425721543 24856441846298 :=
  to6576668672 until6442450944

theorem psiBoundOn_11_6576668672 : Buthe.PsiBoundOn 11 6576668672 := until6576668672 |>.2
#print axioms psiBoundOn_11_6576668672
end Psi094.Range34
