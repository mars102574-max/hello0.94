/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Zeta.Zeros.HardyZ
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Interval.Basic
public import Zeta.RiemannSiegel.Defs

@[expose] public section

namespace Zeta.Certificates

structure ZIntervalEM extends NonemptyInterval ℝ where
  fstCutoff : ℕ
  sndCutoff : ℕ
  fstBernoulli : ℕ
  sndBernoulli : ℕ

abbrev ZIntervalRS := NonemptyInterval ℝ

noncomputable abbrev ZIntervalEM.fstVal (I : ZIntervalEM) : ℝ :=
  hardyZApproximantEM I.fstBernoulli I.fstCutoff I.fst

noncomputable abbrev ZIntervalEM.sndVal (I : ZIntervalEM) : ℝ :=
  hardyZApproximantEM I.sndBernoulli I.sndCutoff I.snd

noncomputable abbrev ZIntervalRS.fstVal (I : ZIntervalRS) : ℝ :=
  hardyZApproximantRS I.fst

noncomputable abbrev ZIntervalRS.sndVal (I : ZIntervalRS) : ℝ :=
  hardyZApproximantRS I.snd

noncomputable abbrev ZIntervalRS.fstVal₀ (I : ZIntervalRS) : ℝ :=
  hardyZApproximantRS₀ I.fst

noncomputable abbrev ZIntervalRS.sndVal₀ (I : ZIntervalRS) : ℝ :=
  hardyZApproximantRS₀ I.snd

structure ZIntervalEM.Certificate (I : ZIntervalEM) where
  fst_nonneg : 0 ≤ I.fst
  fstBernoulli_pos : 0 < I.fstBernoulli
  fstCutoff_pos : 0 < I.fstCutoff
  sndBernoulli_pos : 0 < I.sndBernoulli
  sndCutoff_pos : 0 < I.sndCutoff
  is_sign_change : I.fstVal * I.sndVal < 0
  fst_error : ‖I.fstVal‖ > hardyZErrorBoundEM I.fstBernoulli I.fstCutoff I.fst
  snd_error : ‖I.sndVal‖ > hardyZErrorBoundEM I.sndBernoulli I.sndCutoff I.snd

structure ZIntervalRS.Certificate (I : ZIntervalRS) where
  le_fst : 32 * Real.pi ≤ I.fst
  is_sign_change : I.fstVal * I.sndVal < 0
  fst_error : ‖I.fstVal‖ > hardyZErrorBoundRS I.fst
  snd_error : ‖I.sndVal‖ > hardyZErrorBoundRS I.snd

namespace ZIntervalRS.Certificate

variable {I : ZIntervalRS}

theorem le_snd (h : I.Certificate) : 32 * Real.pi ≤ I.snd := h.le_fst.trans I.fst_le_snd

theorem fst_nonneg (h : I.Certificate) : 0 ≤ I.fst :=
  le_trans (by positivity) h.le_fst

theorem sixteen_le_fst_div (h : I.Certificate) : 16 ≤ I.fst / (2 * Real.pi) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [h.le_fst]

theorem sixteen_le_snd_div (h : I.Certificate) : 16 ≤ I.snd / (2 * Real.pi) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [h.le_snd]

end ZIntervalRS.Certificate

structure ZIntervalRS.Certificate₀ (I : ZIntervalRS) where
  le_fst : 32 * Real.pi ≤ I.fst
  is_sign_change : I.fstVal₀ * I.sndVal₀ < 0
  fst_error : ‖I.fstVal₀‖ > hardyZErrorBoundRS₀ I.fst
  snd_error : ‖I.sndVal₀‖ > hardyZErrorBoundRS₀ I.snd

namespace ZIntervalRS.Certificate₀

variable {I : ZIntervalRS}

theorem le_snd (h : I.Certificate₀) : 32 * Real.pi ≤ I.snd := h.le_fst.trans I.fst_le_snd

theorem fst_nonneg (h : I.Certificate₀) : 0 ≤ I.fst :=
  le_trans (by positivity) h.le_fst

end ZIntervalRS.Certificate₀

abbrev ZIntervalRS.Certified (I : ZIntervalRS) : Prop := I.Certificate ∨ I.Certificate₀

structure CertifiedZeroIntervals where
  intervals : List (NonemptyInterval ℝ)
  fst_nonneg : ∀ I ∈ intervals, 0 ≤ I.fst
  has_zero : ∀ I ∈ intervals, ∃ t ∈ Set.Ioo I.fst I.snd, riemannZeta (1/2 + Complex.I * t) = 0
  disj : intervals.IsChain fun I J ↦ I.snd ≤ J.fst

@[simp]
noncomputable def CertifiedZeroIntervals.height (C : CertifiedZeroIntervals) : ℝ :=
  if h : C.intervals = [] then 0 else (C.intervals.maxOn (fun I ↦ I.snd) h).snd

theorem CertifiedZeroIntervals.le_height (C : CertifiedZeroIntervals)
    {I : NonemptyInterval ℝ} (hI : I ∈ C.intervals) : I.snd ≤ C.height := by
  rw [CertifiedZeroIntervals.height, dite_eq_right (List.ne_nil_of_mem hI)]
  exact List.le_apply_maxOn_of_mem (f := fun I : NonemptyInterval ℝ ↦ I.snd) hI

theorem CertifiedZeroIntervals.pairwise (C : CertifiedZeroIntervals) :
    C.intervals.Pairwise (fun I J ↦ I.snd ≤ J.fst) :=
  have : Trans (fun I J : NonemptyInterval ℝ ↦ I.snd ≤ J.fst)
      (fun I J : NonemptyInterval ℝ ↦ I.snd ≤ J.fst)
      (fun I J : NonemptyInterval ℝ ↦ I.snd ≤ J.fst) :=
    ⟨fun {_ b _} hab hbc ↦ (hab.trans b.fst_le_snd).trans hbc⟩
  List.isChain_iff_pairwise.mp C.disj

end Zeta.Certificates

open Zeta.Certificates

theorem Zeta.Certificates.mul_pos_of_abs_sub_lt {a b : ℝ} (h : |a - b| < |b|) :
    0 < a * b := by
  nlinarith [mul_self_lt_mul_self (abs_nonneg (a - b)) h, abs_mul_abs_self (a - b),
    abs_mul_abs_self b, sq_nonneg a]

theorem riemannZeta.exists_zero_of_zIntervalEM_certificate (I : ZIntervalEM) (h : I.Certificate) :
    ∃ t ∈ Set.Ioo I.fst I.snd, riemannZeta (1 / 2 + Complex.I * t) = 0 := by
  have hlr : I.fst ≤ I.snd := I.fst_le_snd
  have hr0 : 0 ≤ I.snd := h.fst_nonneg.trans hlr
  have hL : |Zeta.hardyZ I.fst - I.fstVal| < |I.fstVal| :=
    (abs_hardyZRemainderEM_le h.fstBernoulli_pos h.fstCutoff_pos h.fst_nonneg).trans_lt
      (by simpa [Real.norm_eq_abs] using h.fst_error)
  have hR : |Zeta.hardyZ I.snd - I.sndVal| < |I.sndVal| :=
    (abs_hardyZRemainderEM_le h.sndBernoulli_pos h.sndCutoff_pos hr0).trans_lt
      (by simpa [Real.norm_eq_abs] using h.snd_error)
  have hsL : 0 < Zeta.hardyZ I.fst * I.fstVal := mul_pos_of_abs_sub_lt hL
  have hsR : 0 < Zeta.hardyZ I.snd * I.sndVal := mul_pos_of_abs_sub_lt hR
  have hprod : Zeta.hardyZ I.fst * Zeta.hardyZ I.snd < 0 := by
    nlinarith [mul_pos hsL hsR, h.is_sign_change]
  have hcont : ContinuousOn Zeta.hardyZ (Set.Icc I.fst I.snd) :=
    continuousOn_hardyZ.mono fun x hx ↦ h.fst_nonneg.trans hx.1
  obtain ⟨t₀, ht₀mem, ht₀⟩ : ∃ t₀ ∈ Set.Icc I.fst I.snd, Zeta.hardyZ t₀ = 0 := by
    rcases mul_neg_iff.mp hprod with ⟨hlp, hrn⟩ | ⟨hln, hrp⟩
    · exact intermediate_value_Icc' hlr hcont ⟨hrn.le, hlp.le⟩
    · exact intermediate_value_Icc hlr hcont ⟨hln.le, hrp.le⟩
  have hlne : Zeta.hardyZ I.fst ≠ 0 := left_ne_zero_of_mul hsL.ne'
  have hrne : Zeta.hardyZ I.snd ≠ 0 := left_ne_zero_of_mul hsR.ne'
  have ht₀Ioo : t₀ ∈ Set.Ioo I.fst I.snd :=
    ⟨lt_of_le_of_ne ht₀mem.1 fun heq ↦ hlne (by rw [heq]; exact ht₀),
     lt_of_le_of_ne ht₀mem.2 fun heq ↦ hrne (by rw [← heq]; exact ht₀)⟩
  exact ⟨t₀, ht₀Ioo, (hardyZ_eq_zero_iff_riemannZeta (h.fst_nonneg.trans ht₀Ioo.1.le)).mp ht₀⟩

namespace Zeta.Certificates

open Complex Set

noncomputable def CertifiedZeroIntervals.zeros (C : CertifiedZeroIntervals) : List ℂ :=
  (C.intervals.pmap (fun I hI ↦ (C.has_zero I hI).choose) (by simp)).map
      fun t : ℝ ↦ 1/2 + I * t

theorem CertifiedZeroIntervals.zeros_empty (C : CertifiedZeroIntervals) (hC : C.intervals = []) :
    C.zeros = [] := by
  simp [CertifiedZeroIntervals.zeros, hC]

theorem CertifiedZeroIntervals.zeros_spec (C : CertifiedZeroIntervals) :
    ∀ z ∈ C.zeros, z.im ∈ Ioo 0 C.height ∧ riemannZeta z = 0 := by
  intro z hz
  simp only [CertifiedZeroIntervals.zeros, List.mem_map] at hz
  rcases hz with ⟨I, hI, rfl⟩
  simp only [one_div, List.mem_pmap] at hI
  obtain ⟨a, ha, rfl⟩ := hI
  have := (C.has_zero a ha).choose_spec
  refine ⟨?_, by grind⟩
  convert Ioo_subset_Ioo (C.fst_nonneg _ ha) (le_height C ha) this.1
  simp

theorem CertifiedZeroIntervals.zeros_length (C : CertifiedZeroIntervals) :
    C.zeros.length = C.intervals.length := by
  simp [CertifiedZeroIntervals.zeros, List.length_map, List.length_pmap]

theorem CertifiedZeroIntervals.zeros_nodup (C : CertifiedZeroIntervals) :
    C.zeros.Nodup := by
  have hpair := C.pairwise
  have hInod : C.intervals.Nodup := by
    rw [show C.intervals.Nodup = List.Pairwise (· ≠ ·) C.intervals from rfl,
      List.pairwise_iff_getElem]
    intro i j hi hj hlt heq
    have hsep := List.pairwise_iff_getElem.mp hpair i j hi hj hlt
    obtain ⟨t, ht, -⟩ := C.has_zero _ (List.getElem_mem hi)
    rw [← heq] at hsep
    exact absurd (ht.1.trans ht.2) (not_lt.mpr hsep)
  have hcomp : ∀ I ∈ C.intervals, ∀ J ∈ C.intervals, I ≠ J →
      I.snd ≤ J.fst ∨ J.snd ≤ I.fst := by
    intro I hI J hJ hne
    have hpg := List.pairwise_iff_getElem.mp hpair
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hI
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hJ
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (hpg i j hi hj h)
    · subst h; exact absurd rfl hne
    · exact Or.inr (hpg j i hj hi h)
  have key : (C.intervals.pmap
      (fun I hI ↦ (C.has_zero I hI).choose) (by simp)).Nodup := by
    refine List.Nodup.pmap (fun I hI J hJ heq ↦ ?_) hInod
    by_contra hne
    have hsI := (C.has_zero I hI).choose_spec.1
    have hsJ := (C.has_zero J hJ).choose_spec.1
    rw [Set.mem_Ioo] at hsI hsJ
    rw [heq] at hsI
    rcases hcomp I hI J hJ hne with h | h
    · linarith [hsI.2, hsJ.1, h]
    · linarith [hsI.1, hsJ.2, h]
  rw [zeros]
  exact List.Nodup.map (f := fun t : ℝ ↦ 1 / 2 + Complex.I * t)
    (fun a b h ↦ by simpa using h) key

theorem CertifiedZeroIntervals.zeros_re (C : CertifiedZeroIntervals) {z : ℂ} (hz : z ∈ C.zeros) :
    z.re = 1 / 2 := by
  simp only [CertifiedZeroIntervals.zeros, List.mem_map] at hz
  rcases hz with ⟨I, hI, rfl⟩
  simp only [one_div, List.mem_pmap] at hI
  obtain ⟨a, ha, rfl⟩ := hI
  simp

theorem CertifiedZeroIntervals.zeros_im (C : CertifiedZeroIntervals) {z : ℂ} (hz : z ∈ C.zeros) :
    z.im ∈ Ioo 0 C.height :=
  (C.zeros_spec z hz).1

theorem CertifiedZeroIntervals.height_le (C : CertifiedZeroIntervals) {r : ℝ} (h0 : 0 ≤ r)
    (hr : ∀ I ∈ C.intervals, I.snd ≤ r) : C.height ≤ r := by
  rw [CertifiedZeroIntervals.height]
  split
  · exact h0
  · exact hr _ List.maxOn_mem

private theorem snd_le_getLast_isChain : ∀ {l : List (NonemptyInterval ℝ)} (hne : l ≠ [])
    (_ : l.IsChain (fun I J ↦ I.snd ≤ J.fst)) {I}, I ∈ l →
    I.snd ≤ (l.getLast hne).snd
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, _, hI => by rw [List.mem_singleton] at hI; subst hI; simp
  | _ :: b :: t, _, hc, _, hI => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast_cons (List.cons_ne_nil b t)]
    rcases List.mem_cons.1 hI with rfl | hI'
    · exact hc.1.trans (b.fst_le_snd.trans
        (snd_le_getLast_isChain (List.cons_ne_nil b t) hc.2 List.mem_cons_self))
    · exact snd_le_getLast_isChain (List.cons_ne_nil b t) hc.2 hI'

theorem CertifiedZeroIntervals.height_le_getLast (C : CertifiedZeroIntervals)
    (hne : C.intervals ≠ []) : C.height ≤ (C.intervals.getLast hne).snd := by
  refine C.height_le (le_trans (C.fst_nonneg _ (List.getLast_mem hne))
    (C.intervals.getLast hne).fst_le_snd) (fun I hI ↦ snd_le_getLast_isChain hne C.disj hI)

theorem CertifiedZeroIntervals.height_le_of_getLast? (C : CertifiedZeroIntervals)
    {I : NonemptyInterval ℝ} {q : ℝ} (h : C.intervals.getLast? = some I) (hq : I.snd ≤ q) :
    C.height ≤ q := by
  have hne : C.intervals ≠ [] := by
    intro he
    rw [he] at h
    simp at h
  refine (C.height_le_getLast hne).trans ?_
  rwa [show C.intervals.getLast hne = I from
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans h)]

end Zeta.Certificates
