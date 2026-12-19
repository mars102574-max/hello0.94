import Psi094.Range34.Closed04
import Psi094.Range34.Block05

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

theorem until5100273664 : Prefix 5100273664 5607788244303426940590 5607791210284123624031 24576894082843 24576907324014 :=
  to5100273664 until4966055936

theorem psiBoundOn_11_5100273664 : Buthe.PsiBoundOn 11 5100273664 := until5100273664 |>.2
#print axioms psiBoundOn_11_5100273664

theorem psiBoundOn_11_5000000000 : Buthe.PsiBoundOn 11 5000000000 :=
  psiBoundOn_mono (by norm_num) (by norm_num) psiBoundOn_11_5100273664
#print axioms psiBoundOn_11_5000000000
end Psi094.Range34
