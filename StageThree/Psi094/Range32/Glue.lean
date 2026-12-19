import Psi094.Range32.Book
import Psi094.Range32.Patterns
import Psi094.Billion.Glue

namespace Psi094.Range32
open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Range32.Data
set_option maxRecDepth 262144
set_option maxHeartbeats 500000


open Psi094.Billion (Prefix)
abbrev Initial := Prefix 1073741824 1180600100642160971713 1180601025771048394560 22863700261868 22863705638718

theorem advance (a z pl ph ll lh ql qh ml mh seg : ℕ) (pp : List PPEntry)
    (ha : seg * width = a) (hz : (seg + 1) * width = z)
    (hI : INIT_LIM_1E8 ≤ a) (hC : CHECK_FROM_1E8 ≤ a)
    (hZ : CHECK_FROM_1E8 ≤ z) (hS : z ≤ stop)
    (hpre : Prefix a pl ph ll lh) (hpow : PPValidRange a z pp)
    (hstep : finalOK (runWide bank seg ⟨pl,ph,ll,lh,pp,true⟩) ql qh ml mh = true) :
    Prefix z ql qh ml mh := by
  have hop : OddPrimesGood z ps :=
    ⟨primes_ok.1, fun p h₁ h₂ hp hpp => primes_ok.2 p h₁ h₂ hp (hpp.trans hS)⟩
  have h := checkWide_sound (i:=seg) (pp:=pp) (pl:=pl) (ph:=ph) (ll:=ll) (lh:=lh)
    (ql:=ql) (qh:=qh) (ml:=ml) (mh:=mh) bank_correct
  rw [ha,hz,max_eq_right hI,max_eq_right hC,max_eq_right hZ] at h
  obtain ⟨state,sub⟩ := h hpre.1 hop hpow hstep
  exact ⟨state,psiBoundOn_append hpre.2 sub⟩

#print axioms advance
end Psi094.Range32
