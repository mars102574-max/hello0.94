import Psi094.Range34.Tiers
import Psi094.Billion.Glue

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveSound Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.Stage3MidRangeKernel
open Psi094.Billion (Prefix)
open Data

abbrev Initial := Prefix 4294967296 4722353865701271474152 4722356363444560657007 24387943668709 24387955337016

theorem advance0 (a z pl ph ll lh ql qh ml mh seg : ℕ) (pp : List PPEntry)
    (ha : seg * width = a) (hz : (seg + 1) * width = z)
    (hI : INIT_LIM_1E8 ≤ a) (hC : CHECK_FROM_1E8 ≤ a)
    (hZ : CHECK_FROM_1E8 ≤ z) (hS : z ≤ 6828212688)
    (hpre : Prefix a pl ph ll lh) (hpow : PPValidRange a z pp)
    (hstep : finalOK (runWide bank0 seg ⟨pl,ph,ll,lh,pp,true⟩) ql qh ml mh = true) :
    Prefix z ql qh ml mh := by
  have h := Psi094.Range32.checkWide_sound (i:=seg) (pp:=pp) (pl:=pl) (ph:=ph) (ll:=ll) (lh:=lh)
    (ql:=ql) (qh:=qh) (ml:=ml) (mh:=mh) bank0_ok
  rw [ha,hz,max_eq_right hI,max_eq_right hC,max_eq_right hZ] at h
  obtain ⟨state,sub⟩ := h hpre.1 (sufficient0 hS) hpow hstep
  exact ⟨state,psiBoundOn_append hpre.2 sub⟩

#print axioms advance0

theorem advance1 (a z pl ph ll lh ql qh ml mh seg : ℕ) (pp : List PPEntry)
    (ha : seg * width = a) (hz : (seg + 1) * width = z)
    (hI : INIT_LIM_1E8 ≤ a) (hC : CHECK_FROM_1E8 ≤ a)
    (hZ : CHECK_FROM_1E8 ≤ z) (hS : z ≤ 11293950528)
    (hpre : Prefix a pl ph ll lh) (hpow : PPValidRange a z pp)
    (hstep : finalOK (runWide bank1 seg ⟨pl,ph,ll,lh,pp,true⟩) ql qh ml mh = true) :
    Prefix z ql qh ml mh := by
  have h := Psi094.Range32.checkWide_sound (i:=seg) (pp:=pp) (pl:=pl) (ph:=ph) (ll:=ll) (lh:=lh)
    (ql:=ql) (qh:=qh) (ml:=ml) (mh:=mh) bank1_ok
  rw [ha,hz,max_eq_right hI,max_eq_right hC,max_eq_right hZ] at h
  obtain ⟨state,sub⟩ := h hpre.1 (sufficient1 hS) hpow hstep
  exact ⟨state,psiBoundOn_append hpre.2 sub⟩

#print axioms advance1

theorem advance2 (a z pl ph ll lh ql qh ml mh seg : ℕ) (pp : List PPEntry)
    (ha : seg * width = a) (hz : (seg + 1) * width = z)
    (hI : INIT_LIM_1E8 ≤ a) (hC : CHECK_FROM_1E8 ≤ a)
    (hZ : CHECK_FROM_1E8 ≤ z) (hS : z ≤ 17179869184)
    (hpre : Prefix a pl ph ll lh) (hpow : PPValidRange a z pp)
    (hstep : finalOK (runWide bank2 seg ⟨pl,ph,ll,lh,pp,true⟩) ql qh ml mh = true) :
    Prefix z ql qh ml mh := by
  have h := Psi094.Range32.checkWide_sound (i:=seg) (pp:=pp) (pl:=pl) (ph:=ph) (ll:=ll) (lh:=lh)
    (ql:=ql) (qh:=qh) (ml:=ml) (mh:=mh) bank2_ok
  rw [ha,hz,max_eq_right hI,max_eq_right hC,max_eq_right hZ] at h
  obtain ⟨state,sub⟩ := h hpre.1 (sufficient2 hS) hpow hstep
  exact ⟨state,psiBoundOn_append hpre.2 sub⟩

#print axioms advance2
end Psi094.Range34
