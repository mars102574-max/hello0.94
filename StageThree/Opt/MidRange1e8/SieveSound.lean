import Opt.MidRange1e8.SieveSoundBase

/-!
# Chunked Soundness Proof for `Opt/MidRange1e8/SieveKernel.lean` (up to `100,663,296 > 10^8`)

Proves:
- `initSmall16384_sound` and `checkInit1e8_sound` (initialization up to `16,384 = 2^14`),
- `PPValidRange` and `ppValidRange_split` (higher prime-power list partitioning across chunks),
- `checkOddPrimesForEnd_sound` (per-chunk filtered prime lists),
- `checkSieveChunk1e8_sound` (independent per-chunk verification handoff yielding
  `ChunkStateGood endB ...` and `Buthe.PsiBoundOn (max CHECK_FROM_1E8 startB) (max CHECK_FROM_1E8 endB)`).
-/

namespace Buthe.Opt.MidRange1e8.SieveSound

open Buthe ArithmeticFunction
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.Stage3MidRangeKernel
open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.MidRange1e8.SieveSoundBase

set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-! ### 1. Higher Prime Powers & `initSmall16384_sound` -/

def isHigherPP (m : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ m = p ^ k

private theorem isHigherPP_iff_primePow_not_prime {m : ℕ} :
    isHigherPP m ↔ IsPrimePow m ∧ ¬ m.Prime := by
  constructor
  · rintro ⟨p, k, hp, hk2, rfl⟩
    refine ⟨hp.isPrimePow.pow (by omega), fun hpr => ?_⟩
    rcases hpr.eq_one_or_self_of_dvd p (dvd_pow_self p (by omega)) with h1 | hself
    · exact hp.ne_one h1
    · have h2 : p * p ≤ p ^ k := (show p * p = p ^ 2 by ring).trans_le (Nat.pow_le_pow_right hp.pos hk2)
      have := hp.two_le; nlinarith
  · rintro ⟨hpp, hnp⟩
    rw [isPrimePow_nat_iff] at hpp; rcases hpp with ⟨p, k, hp, hkpos, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra h
      have hk1 : k = 1 := by omega
      subst hk1; simp at hnp; exact hnp hp
    exact ⟨p, k, hp, hk2, rfl⟩

private theorem primePow_minFac {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : (p ^ k).minFac = p := by
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_pow_self p (by omega))) ?_
  have hq : (p ^ k).minFac.Prime := Nat.minFac_prime (by
    have hk0 : k ≠ 0 := by omega
    have := le_trans hp.two_le (Nat.le_self_pow hk0 p)
    omega)
  rcases hp.eq_one_or_self_of_dvd _ (hq.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))) with h1 | hself
  · exact absurd h1 hq.ne_one
  · rw [hself]

private theorem vonMangoldt_primePow_eq_log {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Λ (p ^ k) = Real.log (p : ℝ) := by
  rw [vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime hp]

private theorem insertPP_spec (item : PPEntry) :
    ∀ pp : List PPEntry,
      pp.Pairwise (fun a b => a.pk < b.pk) →
      (∀ e ∈ pp, e.pk ≠ item.pk) →
      (insertPP item pp).Pairwise (fun a b => a.pk < b.pk) ∧
      (∀ e, e ∈ insertPP item pp ↔ e = item ∨ e ∈ pp)
  | [], _, _ => by simp [insertPP]
  | hd :: tl, hpw, hne => by
    unfold insertPP; rw [List.pairwise_cons] at hpw
    by_cases hle : item.pk ≤ hd.pk
    · simp only [Nat.ble_eq.mpr hle, ite_true]
      have hlt : item.pk < hd.pk := lt_of_le_of_ne hle (hne hd (.head _)).symm
      refine ⟨List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_cons.mpr hpw⟩, fun e => by simp [List.mem_cons]⟩
      rcases List.mem_cons.mp hb with rfl | hbtl
      · exact hlt
      · exact lt_trans hlt (hpw.1 b hbtl)
    · have hf : Nat.ble item.pk hd.pk = false := Bool.eq_false_iff.mpr fun hc => hle (Nat.le_of_ble_eq_true hc)
      simp only [hf, Bool.false_eq_true, ite_false]
      have ⟨hpw', hmem'⟩ := insertPP_spec item tl hpw.2 (fun e he => hne e (.tail _ he))
      refine ⟨List.pairwise_cons.mpr ⟨fun b hb => ?_, hpw'⟩, fun e => by simp only [List.mem_cons, hmem']; tauto⟩
      rcases (hmem' b).mp hb with rfl | hbtl
      · omega
      · exact hpw.1 b hbtl

private noncomputable def psiWithMinFacLt (lim n : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Ioc 0 lim).filter (fun m => m.minFac < n), Λ m

private def ppValid (initLim maxN : ℕ) (P : ℕ → Prop) (pp : List PPEntry) : Prop :=
  pp.Pairwise (fun a b => a.pk < b.pk) ∧
  (∀ e ∈ pp, initLim < e.pk ∧ e.pk ≤ maxN ∧ IsPrimePow e.pk ∧ P e.pk ∧
    (e.lgLo : ℝ) / Q40R ≤ Λ e.pk ∧ Λ e.pk ≤ (e.lgHi : ℝ) / Q40R) ∧
  (∀ m, initLim < m → m ≤ maxN → IsPrimePow m → P m → ∃ e ∈ pp, e.pk = m)

private theorem primePow_lt_pow_succ_iff {p k m : ℕ} (hp : p.Prime) (_hk1 : 1 ≤ k)
    (hm : IsPrimePow m) (hmin : m.minFac = p) :
    m < p ^ (k + 1) ↔ m < p ^ k ∨ m = p ^ k := by
  rw [isPrimePow_nat_iff] at hm; rcases hm with ⟨q, j, hq, hjpos, rfl⟩
  rw [show q = p by rw [← hmin, primePow_minFac hq hjpos]]
  have hmono : ∀ a b : ℕ, p ^ a < p ^ b ↔ a < b := fun a b => Nat.pow_lt_pow_iff_right hp.one_lt
  have hinj : ∀ a b : ℕ, p ^ a = p ^ b ↔ a = b := fun a b => (Nat.pow_right_injective hp.two_le).eq_iff
  rw [hmono, hmono, hinj]; omega

private theorem sum_filter_add_primePow {initLim p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) :
    ∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1))), Λ m =
      (∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)), Λ m) +
      (if p ^ k ≤ initLim then Real.log (p : ℝ) else 0) := by
  have hpkPos : 0 < p ^ k := pow_pos hp.pos k
  have hpkMin : (p ^ k).minFac = p := primePow_minFac hp hk1
  have hpkLt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
  have hsub : (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)) ⊆
      (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1))) := by
    intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
    rcases hm.2 with h | ⟨h1, h2⟩
    · exact ⟨hm.1, Or.inl h⟩
    · exact ⟨hm.1, Or.inr ⟨h1, lt_trans h2 hpkLt⟩⟩
  rw [← Finset.sum_sdiff hsub, add_comm]; congr 1
  by_cases hle : p ^ k ≤ initLim
  · simp only [hle, ite_true]
    have hmem : p ^ k ∈ ((Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1)))) \
        ((Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k))) := by
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨⟨hpkPos, hle⟩, Or.inr ⟨hpkMin, hpkLt⟩⟩, fun h => by rw [hpkMin] at h; rcases h.2 with h1 | ⟨_, h2⟩ <;> omega⟩
    rw [Finset.sum_eq_single (p ^ k)]
    · exact vonMangoldt_primePow_eq_log hp hk1
    · intro m hm hne; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc] at hm
      by_cases hpp : IsPrimePow m
      · exfalso; rcases hm.1.2 with h1 | ⟨hmin, hlt⟩
        · exact hm.2 ⟨hm.1.1, Or.inl h1⟩
        · rcases (primePow_lt_pow_succ_iff hp hk1 hpp hmin).mp hlt with hlt' | rfl
          · exact hm.2 ⟨hm.1.1, Or.inr ⟨hmin, hlt'⟩⟩
          · exact hne rfl
      · exact vonMangoldt_eq_zero_iff.mpr hpp
    · intro habs; exact absurd hmem habs
  · simp only [hle, ite_false]; refine Finset.sum_eq_zero fun m hm => ?_
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc] at hm
    by_cases hpp : IsPrimePow m
    · exfalso; rcases hm.1.2 with h1 | ⟨hmin, hlt⟩
      · exact hm.2 ⟨hm.1.1, Or.inl h1⟩
      · rcases (primePow_lt_pow_succ_iff hp hk1 hpp hmin).mp hlt with hlt' | rfl
        · exact hm.2 ⟨hm.1.1, Or.inr ⟨hmin, hlt'⟩⟩
        · exact hle hm.1.1.2
    · exact vonMangoldt_eq_zero_iff.mpr hpp

private theorem addPowersAux_spec {p lgLo lgHi initLim maxN : ℕ}
    (hp : p.Prime) (hIM : initLim ≤ maxN)
    (hlgLo : (lgLo : ℝ) / Q40R ≤ Real.log (p : ℝ))
    (hlgHi : Real.log (p : ℝ) ≤ (lgHi : ℝ) / Q40R) :
    ∀ (fuel k psiLo psiHi : ℕ) (pp : List PPEntry),
      1 ≤ k → maxN < p ^ (k + fuel) →
      (psiLo : ℝ) / Q40R ≤ ∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)), Λ m →
      ∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)), Λ m ≤ (psiHi : ℝ) / Q40R →
      ppValid initLim maxN (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)) pp →
      let res := addPowersAux p lgLo lgHi initLim maxN fuel (p ^ k) psiLo psiHi pp
      (res.psiLo : ℝ) / Q40R ≤ psiWithMinFacLt initLim (p + 1) ∧
      psiWithMinFacLt initLim (p + 1) ≤ (res.psiHi : ℝ) / Q40R ∧
      ppValid initLim maxN (fun m => m.minFac < p + 1) res.pp
  | 0, k, psiLo, psiHi, pp, _, hmaxLt, hLo, hHi, hpp => by
    unfold addPowersAux; dsimp only; simp only [Nat.add_zero] at hmaxLt
    have hfilt : (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)) =
        (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p + 1) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Ioc]; constructor
      · rintro ⟨hm, h | ⟨_, _⟩⟩ <;> exact ⟨hm, by omega⟩
      · rintro ⟨hm, h⟩; refine ⟨hm, ?_⟩
        by_cases hlt : m.minFac < p
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, lt_of_le_of_lt (hm.2.trans hIM) hmaxLt⟩
    rw [psiWithMinFacLt, ← hfilt]
    refine ⟨hLo, hHi, hpp.1, fun e he => ?_, fun m hm1 hm2 hmpp hmlt => ?_⟩
    · have h := hpp.2.1 e he; refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
      rcases h.2.2.2.1 with hlt | ⟨_, _⟩ <;> omega
    · refine hpp.2.2 m hm1 hm2 hmpp ?_
      by_cases hlt : m.minFac < p
      · exact Or.inl hlt
      · exact Or.inr ⟨by omega, lt_of_le_of_lt hm2 hmaxLt⟩
  | fuel + 1, k, psiLo, psiHi, pp, hk1, hmaxLt, hLo, hHi, hpp => by
    unfold addPowersAux
    by_cases hgt : maxN < p ^ k
    · simp only [Nat.blt_eq.mpr hgt, ite_true]
      have hfilt : (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)) =
          (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p + 1) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Ioc]; constructor
        · rintro ⟨hm, h | ⟨_, _⟩⟩ <;> exact ⟨hm, by omega⟩
        · rintro ⟨hm, h⟩; refine ⟨hm, ?_⟩
          by_cases hlt : m.minFac < p
          · exact Or.inl hlt
          · exact Or.inr ⟨by omega, lt_of_le_of_lt (hm.2.trans hIM) hgt⟩
      rw [psiWithMinFacLt, ← hfilt]
      refine ⟨hLo, hHi, hpp.1, fun e he => ?_, fun m hm1 hm2 hmpp hmlt => ?_⟩
      · have h := hpp.2.1 e he; refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
        rcases h.2.2.2.1 with hlt | ⟨_, _⟩ <;> omega
      · refine hpp.2.2 m hm1 hm2 hmpp ?_
        by_cases hlt : m.minFac < p
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, lt_of_le_of_lt hm2 hgt⟩
    · have hbltF : Nat.blt maxN (p ^ k) = false := Bool.eq_false_iff.mpr fun hc => hgt (Nat.blt_eq.mp hc)
      simp only [hbltF, Bool.false_eq_true, ite_false]
      have hmulPow : Nat.mul (p ^ k) p = p ^ (k + 1) := by rw [nat_mul_eq, pow_succ]
      have hsumStep := sum_filter_add_primePow (initLim := initLim) hp hk1
      have hmaxNext : maxN < p ^ (k + 1 + fuel) := by rwa [show k + 1 + fuel = k + (fuel + 1) by omega]
      by_cases hleI : p ^ k ≤ initLim
      · simp only [Nat.ble_eq.mpr hleI, ite_true, hmulPow]; simp only [hleI, ite_true] at hsumStep
        have hLo' : ((Nat.add psiLo lgLo : ℕ) : ℝ) / Q40R ≤
            ∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1))), Λ m := by
          rw [nat_add_eq, Nat.cast_add, add_div, hsumStep]; linarith
        have hHi' : ∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1))), Λ m ≤
            ((Nat.add psiHi lgHi : ℕ) : ℝ) / Q40R := by
          rw [nat_add_eq, Nat.cast_add, add_div, hsumStep]; linarith
        have hpp' : ppValid initLim maxN (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1))) pp := by
          refine ⟨hpp.1, fun e he => ?_, fun m hm1 hm2 hmpp hpred => ?_⟩
          · have h := hpp.2.1 e he; refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
            rcases h.2.2.2.1 with hlt | ⟨heq, hlt⟩
            · exact Or.inl hlt
            · exact Or.inr ⟨heq, lt_trans hlt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k))⟩
          · refine hpp.2.2 m hm1 hm2 hmpp ?_
            rcases hpred with hlt | ⟨hmin, hlt⟩
            · exact Or.inl hlt
            · rcases (primePow_lt_pow_succ_iff hp hk1 hmpp hmin).mp hlt with hlt' | rfl
              · exact Or.inr ⟨hmin, hlt'⟩
              · omega
        exact addPowersAux_spec hp hIM hlgLo hlgHi fuel (k + 1) _ _ pp (by omega) hmaxNext hLo' hHi' hpp'
      · have hbleIF : Nat.ble (p ^ k) initLim = false := Bool.eq_false_iff.mpr fun hc => hleI (Nat.le_of_ble_eq_true hc)
        simp only [hbleIF, Bool.false_eq_true, ite_false, hmulPow]; simp only [hleI, ite_false, add_zero] at hsumStep
        have hne : ∀ e ∈ pp, e.pk ≠ p ^ k := by
          intro e he heq; have h := hpp.2.1 e he; rw [heq] at h; dsimp only at h
          rw [primePow_minFac hp hk1] at h; rcases h.2.2.2.1 with hlt | ⟨_, hlt⟩ <;> omega
        have ⟨hpw', hmem'⟩ := insertPP_spec ⟨p ^ k, lgLo, lgHi⟩ pp hpp.1 hne
        have hpp' : ppValid initLim maxN (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1)))
            (insertPP ⟨p ^ k, lgLo, lgHi⟩ pp) := by
          refine ⟨hpw', fun e he => ?_, fun m hm1 hm2 hmpp hpred => ?_⟩
          · rcases (hmem' e).mp he with rfl | hepp
            · dsimp only
              refine ⟨by omega, by omega, hp.isPrimePow.pow (by omega),
                Or.inr ⟨primePow_minFac hp hk1, Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)⟩, ?_, ?_⟩
              · rw [vonMangoldt_primePow_eq_log hp hk1]; exact hlgLo
              · rw [vonMangoldt_primePow_eq_log hp hk1]; exact hlgHi
            · have h := hpp.2.1 e hepp; refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
              rcases h.2.2.2.1 with hlt | ⟨heq, hlt⟩
              · exact Or.inl hlt
              · exact Or.inr ⟨heq, lt_trans hlt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k))⟩
          · rcases hpred with hlt | ⟨hmin, hlt⟩
            · obtain ⟨e, he, rfl⟩ := hpp.2.2 m hm1 hm2 hmpp (Or.inl hlt)
              exact ⟨e, (hmem' e).mpr (Or.inr he), rfl⟩
            · rcases (primePow_lt_pow_succ_iff hp hk1 hmpp hmin).mp hlt with hlt' | rfl
              · obtain ⟨e, he, rfl⟩ := hpp.2.2 m hm1 hm2 hmpp (Or.inr ⟨hmin, hlt'⟩)
                exact ⟨e, (hmem' e).mpr (Or.inr he), rfl⟩
              · exact ⟨⟨p ^ k, lgLo, lgHi⟩, (hmem' _).mpr (Or.inl rfl), rfl⟩
        exact addPowersAux_spec hp hIM hlgLo hlgHi fuel (k + 1) psiLo psiHi _ (by omega) hmaxNext
          (by rw [hsumStep]; exact hLo) (by rw [hsumStep]; exact hHi) hpp'

private theorem initSmallAux_spec_16384 {compMask maxN powFuel : ℕ}
    (hMask : ∀ m, 3 ≤ m → m ≤ 16383 → m % 2 = 1 → (compMask.testBit (m / 2) = false ↔ m.Prime))
    (hIM : INIT_LIM_1E8 ≤ maxN) (hMaxLe : maxN ≤ INIT_LIM_1E8 * INIT_LIM_1E8)
    (hFuel : maxN < 2 ^ (1 + powFuel)) :
    ∀ (rem n prevLo prevHi psiLo psiHi : ℕ) (ops : List ℕ) (pp : List PPEntry),
      2 ≤ n → n + rem = INIT_LIM_1E8 + 1 →
      (32 < n → (prevLo : ℝ) / Q40R ≤ Real.log ((n - 1 : ℕ) : ℝ) ∧
                 Real.log ((n - 1 : ℕ) : ℝ) ≤ (prevHi : ℝ) / Q40R) →
      (psiLo : ℝ) / Q40R ≤ psiWithMinFacLt INIT_LIM_1E8 n →
      psiWithMinFacLt INIT_LIM_1E8 n ≤ (psiHi : ℝ) / Q40R →
      (∀ d ∈ ops, 3 ≤ d ∧ d % 2 = 1 ∧ d.Prime) →
      (∀ p, 3 ≤ p → p < n → p % 2 = 1 → p.Prime → p * p ≤ maxN → p ∈ ops) →
      ppValid INIT_LIM_1E8 maxN (fun m => m.minFac < n) pp →
      let st := initSmallAux compMask INIT_LIM_1E8 maxN powFuel rem n prevLo prevHi psiLo psiHi ops pp
      (st.psiLo : ℝ) / Q40R ≤ Chebyshev.psi (INIT_LIM_1E8 : ℝ) ∧
      Chebyshev.psi (INIT_LIM_1E8 : ℝ) ≤ (st.psiHi : ℝ) / Q40R ∧
      (st.lgLo : ℝ) / Q40R ≤ Real.log (INIT_LIM_1E8 : ℝ) ∧
      Real.log (INIT_LIM_1E8 : ℝ) ≤ (st.lgHi : ℝ) / Q40R ∧
      (∀ d ∈ st.oddPrimes, 3 ≤ d ∧ d % 2 = 1 ∧ d.Prime) ∧
      (∀ p, 3 ≤ p → p % 2 = 1 → p.Prime → p * p ≤ maxN → p ∈ st.oddPrimes) ∧
      st.pp.Pairwise (fun a b => a.pk < b.pk) ∧
      (∀ e ∈ st.pp, INIT_LIM_1E8 < e.pk ∧ e.pk ≤ maxN ∧ isHigherPP e.pk ∧
        (e.lgLo : ℝ) / Q40R ≤ Λ e.pk ∧ Λ e.pk ≤ (e.lgHi : ℝ) / Q40R) ∧
      (∀ m, INIT_LIM_1E8 < m → m ≤ maxN → isHigherPP m → ∃ e ∈ st.pp, e.pk = m)
  | 0, n, prevLo, prevHi, psiLo, psiHi, ops, pp, hn2, hsum, hprev, hpsiLo, hpsiHi, hops1, hops2, hpp => by
    unfold initSmallAux; dsimp only
    have hnEq : n = INIT_LIM_1E8 + 1 := by omega
    subst hnEq
    have hlog := hprev (by unfold INIT_LIM_1E8; omega)
    rw [show INIT_LIM_1E8 + 1 - 1 = INIT_LIM_1E8 by omega] at hlog
    have hpsiEq : psiWithMinFacLt INIT_LIM_1E8 (INIT_LIM_1E8 + 1) = Chebyshev.psi (INIT_LIM_1E8 : ℝ) := by
      unfold psiWithMinFacLt Chebyshev.psi; rw [Nat.floor_natCast]
      have hfilt : (Finset.Ioc 0 INIT_LIM_1E8).filter (fun m => m.minFac < INIT_LIM_1E8 + 1) = Finset.Ioc 0 INIT_LIM_1E8 := by
        rw [Finset.filter_eq_self]; intro m hm
        have := Nat.minFac_le (Finset.mem_Ioc.mp hm).1; have := (Finset.mem_Ioc.mp hm).2; omega
      rw [hfilt]
    rw [hpsiEq] at hpsiLo hpsiHi
    refine ⟨hpsiLo, hpsiHi, hlog.1, hlog.2, hops1, fun p hp3 hpOdd hpP hpSq => ?_,
      hpp.1, fun e he => ?_, fun m hm1 hm2 hmh => ?_⟩
    · have hpLe : p ≤ INIT_LIM_1E8 := by nlinarith
      exact hops2 p hp3 (by omega) hpOdd hpP hpSq
    · have h := hpp.2.1 e he
      have hnp : ¬ e.pk.Prime := fun hpr => by have := hpr.minFac_eq; omega
      exact ⟨h.1, h.2.1, isHigherPP_iff_primePow_not_prime.mpr ⟨h.2.2.1, hnp⟩, h.2.2.2.2⟩
    · rcases hmh with ⟨p, k, hp, hk2, rfl⟩
      have hpSq : p * p ≤ p ^ k := (show p * p = p ^ 2 by ring).trans_le (Nat.pow_le_pow_right hp.pos hk2)
      have hpLe : p ≤ INIT_LIM_1E8 := by nlinarith
      exact hpp.2.2 (p ^ k) hm1 hm2 (hp.isPrimePow.pow (by omega))
        (by dsimp only; rw [primePow_minFac hp (by omega)]; omega)
  | rem + 1, n, prevLo, prevHi, psiLo, psiHi, ops, pp, hn2, hsum, hprev, hpsiLo, hpsiHi, hops1, hops2, hpp => by
    have hlogN := nextLog40_sound hn2 hprev
    rw [initSmallAux]
    cases hlgEq : nextLog40 n prevLo prevHi with
    | mk lgLo lgHi =>
      rw [hlgEq] at hlogN
      have hlgLe : lgLo ≤ lgHi := by
        have hR : (lgLo : ℝ) ≤ (lgHi : ℝ) := by
          have := mul_le_mul_of_nonneg_right (hlogN.1.trans hlogN.2) Q40R_pos.le
          rwa [div_mul_cancel₀ _ Q40R_pos.ne', div_mul_cancel₀ _ Q40R_pos.ne'] at this
        exact_mod_cast hR
      dsimp only; simp only [Nat.ble_eq.mpr hlgLe, Bool.not_true, Bool.false_eq_true, ite_false]
      have hisP : (if Nat.beq n 2 then true
          else if Nat.beq (Nat.land n 1) 0 then false
          else Nat.beq (Nat.land (Nat.shiftRight compMask (Nat.shiftRight n 1)) 1) 0) = decide n.Prime := by
        by_cases hn2eq : n = 2
        · subst hn2eq; simp [Nat.beq, Nat.prime_two]
        · have hbeq2 : Nat.beq n 2 = false := Bool.eq_false_iff.mpr fun h => hn2eq (Nat.eq_of_beq_eq_true h)
          simp only [hbeq2, Bool.false_eq_true, ite_false]; rw [nat_land_one]
          by_cases heven : n % 2 = 0
          · simp only [Nat.beq_eq.mpr heven, ite_true]
            have hnp : ¬ n.Prime := fun hp => by rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero heven) with h1 | h2 <;> omega
            simp [hnp]
          · have hbeqE : Nat.beq (n % 2) 0 = false := Bool.eq_false_iff.mpr fun h => heven (Nat.eq_of_beq_eq_true h)
            simp only [hbeqE, Bool.false_eq_true, ite_false]
            have hnOdd : n % 2 = 1 := by omega
            have hn3 : 3 ≤ n := by omega
            have hnLim : n ≤ 16383 := by unfold INIT_LIM_1E8 at hsum; omega
            have hbit : Nat.land (Nat.shiftRight compMask (Nat.shiftRight n 1)) 1 =
                if compMask.testBit (n / 2) then 1 else 0 := by
              rw [nat_land_one, nat_shiftRight_div, nat_shiftRight_div, show (2 ^ 1 : ℕ) = 2 by norm_num,
                Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
              rcases Nat.mod_two_eq_zero_or_one (compMask / 2 ^ (n / 2)) with h | h <;> simp [h]
            rw [hbit]
            by_cases hp : n.Prime
            · simp [(hMask n hn3 hnLim hnOdd).mpr hp, hp]
            · have htb : compMask.testBit (n / 2) = true := by
                by_contra h; exact hp ((hMask n hn3 hnLim hnOdd).mp (Bool.eq_false_iff.mpr h))
              simp [htb, hp, Nat.beq]
      rw [hisP]
      have hprevNext : 32 < n + 1 → (lgLo : ℝ) / Q40R ≤ Real.log ((n + 1 - 1 : ℕ) : ℝ) ∧
          Real.log ((n + 1 - 1 : ℕ) : ℝ) ≤ (lgHi : ℝ) / Q40R := fun _ => ⟨by simpa using hlogN.1, by simpa using hlogN.2⟩
      by_cases hp : n.Prime
      · simp only [decide_eq_true hp, ite_true]
        have hmaxPow : maxN < n ^ (1 + powFuel) := lt_of_lt_of_le hFuel (Nat.pow_le_pow_left hp.two_le (1 + powFuel))
        have hfilt0 : (Finset.Ioc 0 INIT_LIM_1E8).filter (fun m => m.minFac < n ∨ (m.minFac = n ∧ m < n ^ 1)) =
            (Finset.Ioc 0 INIT_LIM_1E8).filter (fun m => m.minFac < n) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Ioc, pow_one]; constructor
          · rintro ⟨hm, hlt | ⟨_, hlt⟩⟩
            · exact ⟨hm, hlt⟩
            · have := Nat.minFac_le hm.1; omega
          · rintro ⟨hm, hlt⟩; exact ⟨hm, Or.inl hlt⟩
        have hpp0 : ppValid INIT_LIM_1E8 maxN (fun m => m.minFac < n ∨ (m.minFac = n ∧ m < n ^ 1)) pp := by
          refine ⟨hpp.1, fun e he => ?_, fun m hm1 hm2 hmpp hpred => ?_⟩
          · have h := hpp.2.1 e he; exact ⟨h.1, h.2.1, h.2.2.1, Or.inl h.2.2.2.1, h.2.2.2.2⟩
          · refine hpp.2.2 m hm1 hm2 hmpp ?_
            rcases hpred with hlt | ⟨_, hlt⟩
            · exact hlt
            · have := Nat.minFac_le (by omega : 1 ≤ m); rw [pow_one] at hlt; omega
        have hpow := addPowersAux_spec hp hIM hlogN.1 hlogN.2 powFuel 1 psiLo psiHi pp (by omega) hmaxPow
          (by rw [hfilt0]; exact hpsiLo) (by rw [hfilt0]; exact hpsiHi) hpp0
        rw [pow_one] at hpow
        cases hpowEq : addPowersAux n lgLo lgHi INIT_LIM_1E8 maxN powFuel n psiLo psiHi pp with
        | mk psiLo' psiHi' pp' =>
          rw [hpowEq] at hpow; dsimp only at hpow ⊢; rw [nat_add_eq]
          refine initSmallAux_spec_16384 hMask hIM hMaxLe hFuel rem (n + 1) lgLo lgHi psiLo' psiHi' _ pp'
            (by omega) (by omega) hprevNext hpow.1 hpow.2.1 ?_ ?_ hpow.2.2
          · intro d hd
            by_cases hc : 3 ≤ n ∧ n * n ≤ maxN
            · have hbt : (Nat.ble 3 n && Nat.ble (Nat.mul n n) maxN) = true := by
                rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, nat_mul_eq]; exact hc
              simp only [hbt, ite_true, List.mem_cons] at hd
              rcases hd with rfl | hd'
              · refine ⟨hc.1, ?_, hp⟩; by_contra h
                rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h1 | h2 <;> omega
              · exact hops1 d hd'
            · have hbf : (Nat.ble 3 n && Nat.ble (Nat.mul n n) maxN) = false := by
                rw [Bool.and_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff, ne_eq, ne_eq, Nat.ble_eq, Nat.ble_eq, nat_mul_eq]; tauto
              simp only [hbf, Bool.false_eq_true, ite_false] at hd; exact hops1 d hd
          · intro p hp3 hpLt hpOdd hpP hpSq
            by_cases hpeq : p = n
            · subst hpeq
              have hbt : (Nat.ble 3 p && Nat.ble (Nat.mul p p) maxN) = true := by
                rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, nat_mul_eq]; exact ⟨hp3, hpSq⟩
              simp only [hbt, ite_true, List.mem_cons, true_or]
            · have hmem := hops2 p hp3 (by omega) hpOdd hpP hpSq
              split_ifs <;> [exact List.mem_cons_of_mem _ hmem; exact hmem]
      · simp only [decide_eq_false hp, Bool.false_eq_true, ite_false]
        have hnoMin : ∀ m : ℕ, 1 ≤ m → m.minFac ≠ n := fun m hm1 heq => by
          by_cases hmEq1 : m = 1
          · subst hmEq1; simp at heq; omega
          · exact hp (heq ▸ Nat.minFac_prime hmEq1)
        have hpsiSame : psiWithMinFacLt INIT_LIM_1E8 (n + 1) = psiWithMinFacLt INIT_LIM_1E8 n := by
          unfold psiWithMinFacLt; congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · rintro ⟨hm, hlt⟩; have := hnoMin m hm.1; exact ⟨hm, by omega⟩
          · rintro ⟨hm, hlt⟩; exact ⟨hm, by omega⟩
        have hppSame : ppValid INIT_LIM_1E8 maxN (fun m => m.minFac < n + 1) pp := by
          refine ⟨hpp.1, fun e he => ?_, fun m hm1 hm2 hmpp hlt => ?_⟩
          · have h := hpp.2.1 e he; exact ⟨h.1, h.2.1, h.2.2.1, by omega, h.2.2.2.2⟩
          · have := hnoMin m (by omega); exact hpp.2.2 m hm1 hm2 hmpp (by omega)
        rw [nat_add_eq]
        refine initSmallAux_spec_16384 hMask hIM hMaxLe hFuel rem (n + 1) lgLo lgHi psiLo psiHi ops pp
          (by omega) (by omega) hprevNext (hpsiSame ▸ hpsiLo) (hpsiSame ▸ hpsiHi) hops1 ?_ hppSame
        intro p hp3 hpLt hpOdd hpP hpSq
        have hne : p ≠ n := fun heq => hp (heq ▸ hpP)
        exact hops2 p hp3 (by omega) hpOdd hpP hpSq

/-- Sound enclosure of `Chebyshev.psi (effB)` and `Real.log (effB)` at boundary `effB`. -/
def ChunkStateGood (effB psiLo psiHi lgLo lgHi : ℕ) : Prop :=
  (psiLo : ℝ) / Q40R ≤ Chebyshev.psi (effB : ℝ) ∧
  Chebyshev.psi (effB : ℝ) ≤ (psiHi : ℝ) / Q40R ∧
  (lgLo : ℝ) / Q40R ≤ Real.log (effB : ℝ) ∧
  Real.log (effB : ℝ) ≤ (lgHi : ℝ) / Q40R

/-- Soundness of odd sieve primes covering all odd primes `p` with `p^2 ≤ bound`. -/
def OddPrimesGood (bound : ℕ) (ops : List ℕ) : Prop :=
  (∀ d ∈ ops, 3 ≤ d ∧ d % 2 = 1 ∧ d.Prime) ∧
  (∀ p, 3 ≤ p → p % 2 = 1 → p.Prime → p * p ≤ bound → p ∈ ops)

/-- Complete strictly-ordered list of ALL higher prime powers `p^k ∈ (lo, hi]` with sound Q40 logs. -/
def PPValidRange (lo hi : ℕ) (pp : List PPEntry) : Prop :=
  pp.Pairwise (fun a b => a.pk < b.pk) ∧
  (∀ e ∈ pp, lo < e.pk ∧ e.pk ≤ hi ∧ isHigherPP e.pk ∧
    (e.lgLo : ℝ) / Q40R ≤ Λ e.pk ∧ Λ e.pk ≤ (e.lgHi : ℝ) / Q40R) ∧
  (∀ m, lo < m → m ≤ hi → isHigherPP m → ∃ e ∈ pp, e.pk = m)

theorem initSmall16384_sound {maxN : ℕ}
    (hIM : INIT_LIM_1E8 ≤ maxN) (hMaxLe : maxN ≤ INIT_LIM_1E8 * INIT_LIM_1E8) :
    let st := initSmall16384 maxN
    ChunkStateGood INIT_LIM_1E8 st.psiLo st.psiHi st.lgLo st.lgHi ∧
    OddPrimesGood maxN st.oddPrimes ∧
    PPValidRange INIT_LIM_1E8 maxN st.pp := by
  unfold initSmall16384
  have hpsi2 : psiWithMinFacLt INIT_LIM_1E8 2 = 0 := by
    unfold psiWithMinFacLt; refine Finset.sum_eq_zero fun m hm => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    have hm1 : m = 1 := by by_contra hne; have := (Nat.minFac_prime hne).two_le; omega
    subst hm1; simp
  have hFuel28 : maxN < 2 ^ (1 + 28) := by
    have : INIT_LIM_1E8 * INIT_LIM_1E8 < 2 ^ (1 + 28) := by unfold INIT_LIM_1E8; norm_num
    omega
  have h := initSmallAux_spec_16384 (fun _ h3 hle hodd => smallCompMask16384_prime h3 hle hodd)
    hIM hMaxLe hFuel28 (Nat.sub INIT_LIM_1E8 1) 2 0 0 0 0 [] []
    (by omega) (by unfold INIT_LIM_1E8; norm_num) (by omega)
    (by rw [hpsi2]; simp) (by rw [hpsi2]; simp)
    (by simp) (by intro p _ hlt; omega)
    ⟨List.Pairwise.nil, by simp, fun m hm1 _ _ hlt => by
      have := (Nat.minFac_prime (by unfold INIT_LIM_1E8 at hm1; omega : m ≠ 1)).two_le; omega⟩
  exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
    ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩

private theorem ppEntryBeq_eq {a b : PPEntry} (h : ppEntryBeq a b = true) : a = b := by
  cases a; cases b; unfold ppEntryBeq at h; simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

theorem ppListBeq_eq : ∀ {xs ys : List PPEntry}, ppListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ppListBeq] at h
  | _ :: _, [], h => by simp [ppListBeq] at h
  | x :: xs, y :: ys, h => by
    unfold ppListBeq at h; simp only [Bool.and_eq_true] at h
    rw [ppEntryBeq_eq h.1, ppListBeq_eq h.2]

theorem natListBeq_eq : ∀ {xs ys : List ℕ}, natListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [natListBeq] at h
  | _ :: _, [], h => by simp [natListBeq] at h
  | x :: xs, y :: ys, h => by
    unfold natListBeq at h; simp only [Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, natListBeq_eq h.2]

theorem checkInit1e8_sound {maxN psiLo psiHi lgLo lgHi : ℕ}
    {oddPrimes : List ℕ} {pp : List PPEntry}
    (hIM : INIT_LIM_1E8 ≤ maxN) (hMaxLe : maxN ≤ INIT_LIM_1E8 * INIT_LIM_1E8)
    (hok : checkInit1e8 maxN psiLo psiHi lgLo lgHi oddPrimes pp = true) :
    ChunkStateGood INIT_LIM_1E8 psiLo psiHi lgLo lgHi ∧
    OddPrimesGood maxN oddPrimes ∧
    PPValidRange INIT_LIM_1E8 maxN pp := by
  have h0 := initSmall16384_sound hIM hMaxLe
  unfold checkInit1e8 at hok
  generalize hEq : initSmall16384 maxN = st at h0 hok
  cases st with
  | mk pLo pHi lLo lHi ops pp0 =>
    dsimp only at h0 hok
    simp only [Bool.and_eq_true, Nat.beq_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hopsEq⟩, hppEq⟩
    rw [natListBeq_eq hopsEq, ppListBeq_eq hppEq] at h0
    exact h0

theorem checkOddPrimesForEnd_sound {maxN endB : ℕ} {allOps subOps : List ℕ}
    (hLe : endB ≤ maxN) (hAll : OddPrimesGood maxN allOps)
    (hok : checkOddPrimesForEnd endB allOps subOps = true) :
    OddPrimesGood endB subOps := by
  have heq : subOps = allOps.filter (fun p => Nat.ble (Nat.mul p p) endB) := natListBeq_eq hok
  rw [heq]
  refine ⟨fun d hd => hAll.1 d (List.mem_filter.mp hd).1, fun p hp3 hpOdd hpP hpSq => ?_⟩
  rw [List.mem_filter]
  exact ⟨hAll.2 p hp3 hpOdd hpP (hpSq.trans hLe), Nat.ble_eq.mpr (by rw [nat_mul_eq]; exact hpSq)⟩

/-- Split a verified `PPValidRange lo hi (pp1 ++ pp2)` at any cutpoint `mid` (`lo ≤ mid ≤ hi`)
    given pure-`Nat` bounds checks `checkPPBounds lo mid pp1` and `checkPPBounds mid hi pp2`. -/
theorem ppValidRange_split {lo mid hi : ℕ} {pp1 pp2 : List PPEntry}
    (hlm : lo ≤ mid) (hmh : mid ≤ hi)
    (hAll : PPValidRange lo hi (pp1 ++ pp2))
    (h1 : checkPPBounds lo mid pp1 = true)
    (h2 : checkPPBounds mid hi pp2 = true) :
    PPValidRange lo mid pp1 ∧ PPValidRange mid hi pp2 := by
  have hpw := List.pairwise_append.mp hAll.1
  have hb1 : ∀ e ∈ pp1, lo < e.pk ∧ e.pk ≤ mid := fun e he => by
    have := List.all_eq_true.mp h1 e he
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at this; exact this
  have hb2 : ∀ e ∈ pp2, mid < e.pk ∧ e.pk ≤ hi := fun e he => by
    have := List.all_eq_true.mp h2 e he
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at this; exact this
  refine ⟨⟨hpw.1, fun e he => ?_, fun m hm1 hm2 hmh' => ?_⟩,
          ⟨hpw.2.1, fun e he => ?_, fun m hm1 hm2 hmh' => ?_⟩⟩
  · have h0 := hAll.2.1 e (List.mem_append_left _ he)
    exact ⟨(hb1 e he).1, (hb1 e he).2, h0.2.2⟩
  · obtain ⟨e, he, rfl⟩ := hAll.2.2 m hm1 (hm2.trans hmh) hmh'
    rcases List.mem_append.mp he with hL | hR
    · exact ⟨e, hL, rfl⟩
    · exfalso; have := (hb2 e hR).1; omega
  · have h0 := hAll.2.1 e (List.mem_append_right _ he)
    exact ⟨(hb2 e he).1, (hb2 e he).2, h0.2.2⟩
  · obtain ⟨e, he, rfl⟩ := hAll.2.2 m (lt_of_le_of_lt hlm hm1) hm2 hmh'
    rcases List.mem_append.mp he with hL | hR
    · exfalso; have := (hb1 e hL).2; omega
    · exact ⟨e, hR, rfl⟩

/-! ### 2. Chunked Walk Invariant & `checkSieveChunk1e8_sound` -/

private theorem popPPUpTo_spec {hi : ℕ} :
    ∀ (pp : List PPEntry) (lo hiAcc : ℕ),
      pp.Pairwise (fun a b => a.pk < b.pk) →
      (∀ e ∈ pp, (e.lgLo : ℝ) / Q40R ≤ Λ e.pk ∧ Λ e.pk ≤ (e.lgHi : ℝ) / Q40R) →
      let res := popPPUpTo hi pp lo hiAcc
      res.pp.Pairwise (fun a b => a.pk < b.pk) ∧
      (∀ e ∈ res.pp, hi < e.pk) ∧
      (∀ e, e ∈ pp ↔ (e ∈ pp ∧ e.pk ≤ hi) ∨ e ∈ res.pp) ∧
      (∀ e ∈ res.pp, e ∈ pp) ∧
      (res.psiLo : ℝ) / Q40R ≤ (lo : ℝ) / Q40R + ((pp.filter (fun e => decide (e.pk ≤ hi))).map (fun e => Λ e.pk)).sum ∧
      (hiAcc : ℝ) / Q40R + ((pp.filter (fun e => decide (e.pk ≤ hi))).map (fun e => Λ e.pk)).sum ≤ (res.psiHi : ℝ) / Q40R
  | [], lo, hiAcc, _, _ => by simp [popPPUpTo]
  | e :: rest, lo, hiAcc, hpw, hbnd => by
    unfold popPPUpTo; rw [List.pairwise_cons] at hpw
    have heBnd := hbnd e (.head _)
    by_cases hle : e.pk ≤ hi
    · simp only [Nat.ble_eq.mpr hle, ite_true]
      have hih := popPPUpTo_spec (hi := hi) rest (Nat.add lo e.lgLo) (Nat.add hiAcc e.lgHi)
        hpw.2 (fun x hx => hbnd x (.tail _ hx))
      have hfilt : ((e :: rest).filter (fun x => decide (x.pk ≤ hi))).map (fun x => Λ x.pk) =
          Λ e.pk :: (rest.filter (fun x => decide (x.pk ≤ hi))).map (fun x => Λ x.pk) := by simp [hle]
      rw [hfilt, List.sum_cons]
      refine ⟨hih.1, hih.2.1, fun x => ?_, fun x hx => List.mem_cons_of_mem _ (hih.2.2.2.1 x hx), ?_, ?_⟩
      · simp only [List.mem_cons]; constructor
        · rintro (rfl | hx)
          · exact Or.inl ⟨Or.inl rfl, hle⟩
          · rcases (hih.2.2.1 x).mp hx with ⟨hxr, hxle⟩ | hxres
            · exact Or.inl ⟨Or.inr hxr, hxle⟩
            · exact Or.inr hxres
        · rintro (⟨hxr, _⟩ | hxres)
          · exact hxr
          · exact Or.inr (hih.2.2.2.1 x hxres)
      · have h1 := hih.2.2.2.2.1
        have hadd : ((Nat.add lo e.lgLo : ℕ) : ℝ) / Q40R = (lo : ℝ) / Q40R + (e.lgLo : ℝ) / Q40R := by
          rw [nat_add_eq, Nat.cast_add, add_div]
        linarith only [h1, hadd, heBnd.1]
      · have h2 := hih.2.2.2.2.2
        have hadd : ((Nat.add hiAcc e.lgHi : ℕ) : ℝ) / Q40R = (hiAcc : ℝ) / Q40R + (e.lgHi : ℝ) / Q40R := by
          rw [nat_add_eq, Nat.cast_add, add_div]
        linarith only [h2, hadd, heBnd.2]
    · have hf : Nat.ble e.pk hi = false := Bool.eq_false_iff.mpr fun hc => hle (Nat.le_of_ble_eq_true hc)
      simp only [hf, Bool.false_eq_true, ite_false]
      have hfiltEmpty : (e :: rest).filter (fun x => decide (x.pk ≤ hi)) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp only [decide_eq_true_eq, not_le]
        rcases List.mem_cons.mp hx with rfl | hxr
        · omega
        · have := hpw.1 x hxr; omega
      rw [hfiltEmpty, List.map_nil, List.sum_nil, add_zero, add_zero]
      refine ⟨List.pairwise_cons.mpr hpw, fun x hx => ?_, fun x => by tauto, fun _ h => h, le_rfl, le_rfl⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · omega
      · have := hpw.1 x hxr; omega

open Classical in
private theorem list_sum_eq_finset_sum_higherPP {B B' : ℕ} {pp : List PPEntry}
    (hpw : pp.Pairwise (fun a b => a.pk < b.pk))
    (hmem1 : ∀ e ∈ pp, B < e.pk ∧ isHigherPP e.pk)
    (hmem2 : ∀ m, B < m → m ≤ B' → isHigherPP m → ∃ e ∈ pp, e.pk = m) :
    ((pp.filter (fun e => decide (e.pk ≤ B'))).map (fun e => Λ e.pk)).sum =
      ∑ m ∈ (Finset.Ioc B B').filter isHigherPP, Λ m := by
  set l := pp.filter (fun e => decide (e.pk ≤ B'))
  have hnodup : (l.map PPEntry.pk).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (hpw.filter _).imp fun h => ne_of_lt h
  rw [show (l.map (fun e => Λ e.pk)).sum = ((l.map PPEntry.pk).map (fun m => Λ m)).sum by rw [List.map_map]; rfl,
    ← List.sum_toFinset _ hnodup]
  congr 1; ext m
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, Finset.mem_filter, Finset.mem_Ioc, l]
  constructor
  · rintro ⟨e, ⟨hepp, hele⟩, rfl⟩; exact ⟨⟨(hmem1 e hepp).1, hele⟩, (hmem1 e hepp).2⟩
  · rintro ⟨⟨hBm, hmB'⟩, hmh⟩; obtain ⟨e, hepp, rfl⟩ := hmem2 m hBm hmB' hmh; exact ⟨e, ⟨hepp, hmB'⟩, rfl⟩

private theorem psi_Ioc_split {B B' : ℕ} (hBB' : B ≤ B') :
    Chebyshev.psi (B' : ℝ) = Chebyshev.psi (B : ℝ) + ∑ m ∈ Finset.Ioc B B', Λ m := by
  unfold Chebyshev.psi; rw [Nat.floor_natCast, Nat.floor_natCast]
  rw [← Finset.sum_sdiff (Finset.Ioc_subset_Ioc_right hBB'), add_comm]
  congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext m; simp only [Finset.mem_sdiff, Finset.mem_Ioc]; omega

/-- Chunk-local invariant at position `B ∈ [startB, endB]`:
    tracks `(psiLo, psiHi, lgLo, lgHi)` at `effB = max INIT_LIM_1E8 B`, remaining higher
    prime powers in `(effB, endB]`, and `PsiBoundOn (max CHECK_FROM_1E8 startB) (max CHECK_FROM_1E8 effB)`. -/
def WalkInvChunk (startB endB B : ℕ) (st : WalkState) : Prop :=
  st.ok = true →
    let effB := max INIT_LIM_1E8 B
    ChunkStateGood effB st.psiLo st.psiHi st.lgLo st.lgHi ∧
    PPValidRange effB endB st.pp ∧
    Buthe.PsiBoundOn (max CHECK_FROM_1E8 startB) (max CHECK_FROM_1E8 effB)

open Classical in
private theorem stepLeaf_sound_chunk {startB endB leafExp B compBits : ℕ} {st : WalkState}
    (hStartB : startB ≤ B)
    (hBEven : B % 2 = 0)
    (hAlignInit : B < INIT_LIM_1E8 → B + 2 ^ (leafExp + 1) ≤ INIT_LIM_1E8)
    (hAlignCheck : B < CHECK_FROM_1E8 → B + 2 ^ (leafExp + 1) ≤ CHECK_FROM_1E8)
    (hB'Le : B + 2 ^ (leafExp + 1) ≤ endB)
    (hMask : ∀ j < 2 ^ leafExp, INIT_LIM_1E8 ≤ B →
      (compBits.testBit j = false ↔ Nat.Prime (B + 2 * j + 1)))
    (hInv : WalkInvChunk startB endB B st) :
    WalkInvChunk startB endB (B + 2 ^ (leafExp + 1)) (stepLeaf INIT_LIM_1E8 CHECK_FROM_1E8 leafExp B compBits st) := by
  cases st with
  | mk psiLo psiHi lgLo lgHi pp ok =>
    unfold stepLeaf
    cases ok with
    | false => intro h; simp at h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      by_cases hBlt : B < INIT_LIM_1E8
      · simp only [Nat.blt_eq.mpr hBlt, ite_true]
        intro _; have hi := hInv rfl; dsimp only at hi ⊢
        rwa [max_eq_left (hAlignInit hBlt), ← max_eq_left hBlt.le]
      · have hbltF : Nat.blt B INIT_LIM_1E8 = false := Bool.eq_false_iff.mpr fun hc => hBlt (Nat.blt_eq.mp hc)
        simp only [hbltF, Bool.false_eq_true, ite_false]
        have hBGe : INIT_LIM_1E8 ≤ B := by omega
        have hnBits : Nat.shiftLeft 1 leafExp = 2 ^ leafExp := by rw [nat_shiftLeft_mul, one_mul]
        have hW : Nat.shiftLeft (Nat.shiftLeft 1 leafExp) 1 = 2 ^ (leafExp + 1) := by
          rw [hnBits, nat_shiftLeft_mul, pow_one, pow_succ]
        set nBits := 2 ^ leafExp; set W := 2 ^ (leafExp + 1); set B' := B + W
        set allOnes := Nat.sub (Nat.shiftLeft 1 nBits) 1
        set primeBits := Nat.sub allOnes (Nat.land compBits allOnes)
        set c := popPow2 leafExp primeBits
        set lgPair := logStep40 lgLo lgHi B W
        set popRes := popPPUpTo B' pp (Nat.add psiLo (Nat.mul c lgLo)) (Nat.add psiHi (Nat.mul c lgPair.hi))
        have hAllOnes : allOnes = 2 ^ nBits - 1 := by dsimp only [allOnes]; rw [nat_sub_eq, nat_shiftLeft_mul, one_mul]
        have hPrimeTest : ∀ j < nBits, primeBits.testBit j = !compBits.testBit j := fun j hj => by
          have hsub : primeBits = (2 ^ nBits - 1) - (compBits % 2 ^ nBits) := by
            dsimp only [primeBits]; rw [nat_sub_eq, nat_land_eq_and, hAllOnes, Nat.and_two_pow_sub_one_eq_mod]
          rw [hsub, testBit_two_pow_sub_one_sub nBits (compBits % 2 ^ nBits) j (Nat.mod_lt _ (by positivity)) hj,
            Nat.testBit_mod_two_pow]; simp [hj]
        have hcEq : c = ((Finset.Ioc B B').filter Nat.Prime).card := by
          dsimp only [c]; rw [popPow2_sound]; unfold bitCount
          have hsumCard : (Finset.range nBits).sum (fun j => if primeBits.testBit j then 1 else 0) =
              ((Finset.range nBits).filter (fun j => Nat.Prime (B + 2 * j + 1))).card := by
            rw [Finset.card_filter]; refine Finset.sum_congr rfl fun j hj => ?_
            have hjLt := Finset.mem_range.mp hj; rw [hPrimeTest j hjLt]
            have hmp := hMask j hjLt hBGe
            by_cases hpr : Nat.Prime (B + 2 * j + 1)
            · rw [hmp.mpr hpr]; simp [hpr]
            · have hct : compBits.testBit j = true := by by_contra h; exact hpr (hmp.mp (Bool.eq_false_iff.mpr h))
              rw [hct]; simp [hpr]
          rw [hsumCard]; refine Finset.card_bij (fun j _ => B + 2 * j + 1) ?_ (fun _ _ _ _ h => by omega) ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hj ⊢
            have : W = 2 * nBits := by dsimp only [W, nBits]; rw [pow_succ']
            exact ⟨⟨by omega, by omega⟩, hj.2⟩
          · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hm ⊢
            have hmOdd : m % 2 = 1 := by
              by_contra h
              have h2d : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
              unfold INIT_LIM_1E8 at hBGe
              rcases hm.2.eq_one_or_self_of_dvd 2 h2d with h1 | h2 <;> omega
            have hW2 : W = 2 * nBits := by dsimp only [W, nBits]; rw [pow_succ']
            refine ⟨(m - B - 1) / 2, ⟨by omega, ?_⟩, by omega⟩
            simpa [show B + 2 * ((m - B - 1) / 2) + 1 = m by omega] using hm.2
        have hInv0 := hInv rfl; dsimp only at hInv0
        rw [max_eq_right hBGe] at hInv0
        obtain ⟨⟨hPsiLo0, hPsiHi0, hLgLo0, hLgHi0⟩, ⟨hpw0, hpp1, hpp2⟩, hBnd0⟩ := hInv0
        have hLogNext := logStep40_sound (W := W) (by unfold INIT_LIM_1E8 at hBGe; omega) hLgLo0 hLgHi0
        have hPop := popPPUpTo_spec (hi := B') pp (Nat.add psiLo (Nat.mul c lgLo))
          (Nat.add psiHi (Nat.mul c lgPair.hi)) hpw0 (fun e he => (hpp1 e he).2.2.2)
        have hPrimeSumBounds :
            (c : ℝ) * ((lgLo : ℝ) / Q40R) ≤ ∑ m ∈ (Finset.Ioc B B').filter Nat.Prime, Λ m ∧
            ∑ m ∈ (Finset.Ioc B B').filter Nat.Prime, Λ m ≤ (c : ℝ) * ((lgPair.hi : ℝ) / Q40R) := by
          rw [show (c : ℝ) = (((Finset.Ioc B B').filter Nat.Prime).card : ℝ) by exact_mod_cast hcEq]
          constructor
          · calc _ = ∑ _m ∈ (Finset.Ioc B B').filter Nat.Prime, ((lgLo : ℝ) / Q40R) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ m ∈ (Finset.Ioc B B').filter Nat.Prime, Λ m := Finset.sum_le_sum fun m hm => by
                  simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
                  rw [vonMangoldt_apply_prime hm.2]
                  exact hLgLo0.trans (Real.log_le_log (by unfold INIT_LIM_1E8 at hBGe; exact_mod_cast (show 0 < B by omega)) (by exact_mod_cast hm.1.1.le))
          · calc _ ≤ ∑ _m ∈ (Finset.Ioc B B').filter Nat.Prime, ((lgPair.hi : ℝ) / Q40R) := Finset.sum_le_sum fun m hm => by
                  simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
                  rw [vonMangoldt_apply_prime hm.2]
                  exact (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hm.1.2)).trans hLogNext.2
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hIocDecomp : ∑ m ∈ Finset.Ioc B B', Λ m =
            (∑ m ∈ (Finset.Ioc B B').filter Nat.Prime, Λ m) +
            (∑ m ∈ (Finset.Ioc B B').filter isHigherPP, Λ m) := by
          classical
          have hdisj : Disjoint ((Finset.Ioc B B').filter Nat.Prime) ((Finset.Ioc B B').filter isHigherPP) :=
            Finset.disjoint_left.mpr fun m h1 h2 =>
              (isHigherPP_iff_primePow_not_prime.mp (Finset.mem_filter.mp h2).2).2 (Finset.mem_filter.mp h1).2
          rw [← Finset.sum_union hdisj]; symm
          refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) fun m hm hnot => ?_
          simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
          by_cases hppM : IsPrimePow m
          · exfalso; by_cases hpr : m.Prime
            · exact hnot.1 hm hpr
            · exact hnot.2 hm (isHigherPP_iff_primePow_not_prime.mpr ⟨hppM, hpr⟩)
          · exact vonMangoldt_eq_zero_iff.mpr hppM
        have hPPSumEq : ((pp.filter (fun e => decide (e.pk ≤ B'))).map (fun e => Λ e.pk)).sum =
            ∑ m ∈ (Finset.Ioc B B').filter isHigherPP, Λ m :=
          list_sum_eq_finset_sum_higherPP hpw0 (fun e he => ⟨(hpp1 e he).1, (hpp1 e he).2.2.1⟩)
            (fun m hm1 hm2 hmh => hpp2 m hm1 (hm2.trans hB'Le) hmh)
        have hPsiLo' : (popRes.psiLo : ℝ) / Q40R ≤ Chebyshev.psi (B' : ℝ) := by
          have h1 := hPop.2.2.2.2.1
          have hadd : ((Nat.add psiLo (Nat.mul c lgLo) : ℕ) : ℝ) / Q40R = (psiLo : ℝ) / Q40R + (c : ℝ) * ((lgLo : ℝ) / Q40R) := by
            rw [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
          rw [hPPSumEq] at h1; rw [psi_Ioc_split (show B ≤ B' by omega), hIocDecomp]; linarith only [h1, hadd, hPsiLo0, hPrimeSumBounds.1]
        have hPsiHi' : Chebyshev.psi (B' : ℝ) ≤ (popRes.psiHi : ℝ) / Q40R := by
          have h2 := hPop.2.2.2.2.2
          have hadd : ((Nat.add psiHi (Nat.mul c lgPair.hi) : ℕ) : ℝ) / Q40R = (psiHi : ℝ) / Q40R + (c : ℝ) * ((lgPair.hi : ℝ) / Q40R) := by
            rw [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
          rw [hPPSumEq] at h2; rw [psi_Ioc_split (show B ≤ B' by omega), hIocDecomp]; linarith only [h2, hadd, hPsiHi0, hPrimeSumBounds.2]
        have hPPValid' : PPValidRange B' endB popRes.pp := by
          refine ⟨hPop.1, fun e he => ?_, fun m hm1 hm2 hmh => ?_⟩
          · have h0 := hpp1 e (hPop.2.2.2.1 e he); exact ⟨hPop.2.1 e he, h0.2.1, h0.2.2.1, h0.2.2.2⟩
          · obtain ⟨e, hepp, rfl⟩ := hpp2 m (by omega) hm2 hmh
            rcases (hPop.2.2.1 e).mp hepp with ⟨_, hele⟩ | heres
            · omega
            · exact ⟨e, heres, rfl⟩
        have hW' : Nat.shiftLeft nBits 1 = W := by dsimp only [nBits, W]; rw [nat_shiftLeft_mul, pow_one, pow_succ]
        rw [hnBits, hW', nat_add_eq]
        change WalkInvChunk startB endB B'
          (if !(Nat.ble popRes.psiLo popRes.psiHi && Nat.ble lgPair.lo lgPair.hi) then
            WalkState.mk popRes.psiLo popRes.psiHi lgPair.lo lgPair.hi popRes.pp false
           else if Nat.blt B CHECK_FROM_1E8 then
            WalkState.mk popRes.psiLo popRes.psiHi lgPair.lo lgPair.hi popRes.pp true
           else
            let dUp := Nat.sub popRes.psiHi (Nat.shiftLeft B 40)
            let dDn := Nat.sub (Nat.shiftLeft B' 40) psiLo
            let okUp := Nat.ble (Nat.mul 2500 (Nat.mul dUp dUp)) (Nat.mul 2209 (Nat.shiftLeft B 80))
            let okDn := Nat.ble (Nat.mul 2500 (Nat.mul dDn dDn)) (Nat.mul 2209 (Nat.shiftLeft B' 80))
            WalkState.mk popRes.psiLo popRes.psiHi lgPair.lo lgPair.hi popRes.pp (okUp && okDn))
        by_cases hst : (Nat.ble popRes.psiLo popRes.psiHi && Nat.ble lgPair.lo lgPair.hi) = false
        · simp only [hst, Bool.not_false, ite_true]; intro h; simp at h
        · simp only [Bool.eq_true_of_not_eq_false hst, Bool.not_true, Bool.false_eq_true, ite_false]
          by_cases hBchk : B < CHECK_FROM_1E8
          · simp only [Nat.blt_eq.mpr hBchk, ite_true]; intro _; dsimp only
            rw [max_eq_right (by omega : INIT_LIM_1E8 ≤ B'),
              max_eq_left (hAlignCheck hBchk), max_eq_left (by omega : startB ≤ CHECK_FROM_1E8)]
            exact ⟨⟨hPsiLo', hPsiHi', hLogNext.1, hLogNext.2⟩, hPPValid', fun x hx1 hx2 => by linarith⟩
          · have hchkF : Nat.blt B CHECK_FROM_1E8 = false := Bool.eq_false_iff.mpr fun hc => hBchk (Nat.blt_eq.mp hc)
            simp only [hchkF, Bool.false_eq_true, ite_false]; intro hokBoth
            simp only [Bool.and_eq_true] at hokBoth; dsimp only
            rw [max_eq_right (by omega : INIT_LIM_1E8 ≤ B'), max_eq_right (by omega : CHECK_FROM_1E8 ≤ B')]
            rw [max_eq_right (by omega : CHECK_FROM_1E8 ≤ B)] at hBnd0
            have hBlock : Buthe.PsiBoundOn B B' :=
              psiBoundOn_of_block_bounds (by unfold INIT_LIM_1E8 at hBGe; omega) (by omega)
                (hPsiHi'.trans (sq_check_up_sound hokBoth.1)) ((sq_check_dn_sound hokBoth.2).trans hPsiLo0)
            exact ⟨⟨hPsiLo', hPsiHi', hLogNext.1, hLogNext.2⟩, hPPValid', psiBoundOn_append hBnd0 hBlock⟩

private theorem walkTree_sound_chunk {startB endB leafExp : ℕ}
    (hDivInit : 2 ^ (leafExp + 1) ∣ INIT_LIM_1E8)
    (hDivCheck : 2 ^ (leafExp + 1) ∣ CHECK_FROM_1E8) :
    ∀ (d B compBits : ℕ) (st : WalkState),
      startB ≤ B →
      2 ^ (leafExp + 1) ∣ B →
      B + 2 ^ (leafExp + d + 1) ≤ endB →
      (∀ j < 2 ^ (leafExp + d), INIT_LIM_1E8 ≤ B + 2 * j →
        (compBits.testBit j = false ↔ Nat.Prime (B + 2 * j + 1))) →
      WalkInvChunk startB endB B st →
      WalkInvChunk startB endB (B + 2 ^ (leafExp + d + 1))
        (walkTree INIT_LIM_1E8 CHECK_FROM_1E8 leafExp d B compBits st)
  | 0, B, compBits, st, hStartB, hDivB, hLe, hMask, hInv => by
    unfold walkTree; simp only [Nat.add_zero] at hLe hMask ⊢
    have hBEven : B % 2 = 0 := Nat.mod_eq_zero_of_dvd ((show 2 ∣ 2 ^ (leafExp + 1) from ⟨2 ^ leafExp, by rw [pow_succ']⟩).trans hDivB)
    have hAlign : ∀ A : ℕ, 2 ^ (leafExp + 1) ∣ A → B < A → B + 2 ^ (leafExp + 1) ≤ A := by
      intro A ⟨kA, hkA⟩ hlt; rcases hDivB with ⟨kB, hkB⟩
      have hklt : kB < kA := by
        by_contra h
        have hle' : kA ≤ kB := by omega
        have : A ≤ B := by rw [hkA, hkB]; exact Nat.mul_le_mul_left _ hle'
        omega
      calc B + 2 ^ (leafExp + 1) = 2 ^ (leafExp + 1) * (kB + 1) := by rw [hkB]; ring
        _ ≤ 2 ^ (leafExp + 1) * kA := Nat.mul_le_mul_left _ (by omega)
        _ = A := hkA.symm
    exact stepLeaf_sound_chunk hStartB hBEven (hAlign INIT_LIM_1E8 hDivInit) (hAlign CHECK_FROM_1E8 hDivCheck)
      hLe (fun j hj hBge => hMask j hj (by omega)) hInv
  | d + 1, B, compBits, st, hStartB, hDivB, hLe, hMask, hInv => by
    cases st with
    | mk psiLo psiHi lgLo lgHi pp ok =>
      unfold walkTree
      cases ok with
      | false => intro h; simp at h
      | true =>
        dsimp only
        have hHalfBits : Nat.shiftLeft 1 (Nat.add leafExp d) = 2 ^ (leafExp + d) := by rw [nat_shiftLeft_mul, nat_add_eq, one_mul]
        have hHalfW : Nat.shiftLeft (Nat.shiftLeft 1 (Nat.add leafExp d)) 1 = 2 ^ (leafExp + d + 1) := by
          rw [hHalfBits, nat_shiftLeft_mul, pow_one, pow_succ]
        have hMaskLo : Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 (Nat.add leafExp d))) 1 = 2 ^ (2 ^ (leafExp + d)) - 1 := by
          rw [nat_sub_eq, hHalfBits, nat_shiftLeft_mul, one_mul]
        have hPow2 : 2 ^ (leafExp + (d + 1) + 1) = 2 ^ (leafExp + d + 1) + 2 ^ (leafExp + d + 1) := by
          rw [show leafExp + (d + 1) + 1 = (leafExp + d + 1) + 1 by omega, pow_succ]; ring
        have hPowHalf : 2 ^ (leafExp + d + 1) = 2 * 2 ^ (leafExp + d) := by rw [pow_succ']
        have hMaskL : ∀ j < 2 ^ (leafExp + d), INIT_LIM_1E8 ≤ B + 2 * j →
            ((Nat.land compBits (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 (Nat.add leafExp d))) 1)).testBit j = false ↔
              Nat.Prime (B + 2 * j + 1)) := fun j hj hge => by
          rw [nat_land_eq_and, hMaskLo, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
          simp only [hj, decide_true, Bool.true_and]
          exact hMask j (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega))) hge
        have hInvL := walkTree_sound_chunk hDivInit hDivCheck d B _ ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩
          hStartB hDivB (by omega) hMaskL hInv
        have hDivMid : 2 ^ (leafExp + 1) ∣ B + 2 ^ (leafExp + d + 1) := dvd_add hDivB (Nat.pow_dvd_pow 2 (by omega))
        have hMaskR : ∀ j < 2 ^ (leafExp + d), INIT_LIM_1E8 ≤ (B + 2 ^ (leafExp + d + 1)) + 2 * j →
            ((Nat.shiftRight compBits (Nat.shiftLeft 1 (Nat.add leafExp d))).testBit j = false ↔
              Nat.Prime ((B + 2 ^ (leafExp + d + 1)) + 2 * j + 1)) := fun j hj hge => by
          rw [hHalfBits, nat_shiftRight_eq, Nat.testBit_shiftRight]
          have hj2 : 2 ^ (leafExp + d) + j < 2 ^ (leafExp + (d + 1)) := by
            rw [show leafExp + (d + 1) = (leafExp + d) + 1 by omega, pow_succ]; omega
          have hidx : B + 2 * (2 ^ (leafExp + d) + j) + 1 = (B + 2 ^ (leafExp + d + 1)) + 2 * j + 1 := by
            rw [hPowHalf]; ring
          rw [← hidx]; exact hMask (2 ^ (leafExp + d) + j) hj2 (by omega)
        have hInvR := walkTree_sound_chunk hDivInit hDivCheck d (B + 2 ^ (leafExp + d + 1)) _ _
          (by omega) hDivMid (by omega) hMaskR hInvL
        rw [nat_add_eq, hHalfW]
        rwa [show B + 2 ^ (leafExp + d + 1) + 2 ^ (leafExp + d + 1) = B + 2 ^ (leafExp + (d + 1) + 1) by rw [hPow2]; omega] at hInvR

private theorem segLeafExp1e8_le_10 (segIdx : ℕ) : segLeafExp1e8 segIdx ≤ 10 := by
  unfold segLeafExp1e8; split_ifs <;> omega

private theorem runOneSegment1e8_sound {oddPrimes : List ℕ} {startB endB segIdx : ℕ} {st : WalkState}
    (hOps : OddPrimesGood endB oddPrimes)
    (hStartLe : startB ≤ segIdx * SEG_W_1E8)
    (hSegLe : (segIdx + 1) * SEG_W_1E8 ≤ endB)
    (hInv : WalkInvChunk startB endB (segIdx * SEG_W_1E8) st) :
    WalkInvChunk startB endB ((segIdx + 1) * SEG_W_1E8) (runOneSegment1e8 oddPrimes segIdx st) := by
  cases st with
  | mk psiLo psiHi lgLo lgHi pp ok =>
    unfold runOneSegment1e8
    cases ok with
    | false => intro h; simp at h
    | true =>
      dsimp only
      set segStart := Nat.mul segIdx SEG_W_1E8
      set leafExp := segLeafExp1e8 segIdx
      set depth := Nat.sub SEG_EXP_1E8 leafExp
      have hSegStart : segStart = segIdx * SEG_W_1E8 := nat_mul_eq _ _
      have hle10 : leafExp ≤ 10 := segLeafExp1e8_le_10 segIdx
      have hExpSum : leafExp + depth = SEG_EXP_1E8 := by dsimp only [depth]; rw [nat_sub_eq]; unfold SEG_EXP_1E8; omega
      have hPowBits : 2 ^ (leafExp + depth) = SEG_BITS_1E8 := by rw [hExpSum]; decide
      have hPowSeg : 2 ^ (leafExp + depth + 1) = SEG_W_1E8 := by rw [hExpSum]; decide
      have hDivInit : 2 ^ (leafExp + 1) ∣ INIT_LIM_1E8 := by
        rw [show INIT_LIM_1E8 = 2 ^ 14 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      have hDivCheck : 2 ^ (leafExp + 1) ∣ CHECK_FROM_1E8 := by
        rw [show CHECK_FROM_1E8 = 2 ^ 21 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      have hDivSegW : 2 ^ (leafExp + 1) ∣ SEG_W_1E8 := by
        rw [show SEG_W_1E8 = 2 ^ 18 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      have hDivStart : 2 ^ (leafExp + 1) ∣ segStart := by rw [hSegStart]; exact dvd_mul_of_dvd_right hDivSegW segIdx
      have hStartEven : segStart % 2 = 0 := by rw [hSegStart]; unfold SEG_W_1E8; omega
      have hMask : ∀ j < 2 ^ (leafExp + depth), INIT_LIM_1E8 ≤ segStart + 2 * j →
          ((buildSegCompMask segStart SEG_BITS_1E8 oddPrimes 0).testBit j = false ↔
            Nat.Prime (segStart + 2 * j + 1)) := by
        intro j hj hge
        have hjBits : j < SEG_BITS_1E8 := hPowBits ▸ hj
        have htb := buildSegCompMask_testBit hStartEven hjBits oddPrimes 0 (fun d hd => ⟨(hOps.1 d hd).1, (hOps.1 d hd).2.1⟩)
        rw [Nat.zero_testBit] at htb
        set n := segStart + 2 * j + 1
        have hn3 : 3 ≤ n := by dsimp only [n]; unfold INIT_LIM_1E8 at hge; omega
        have hnOdd : n % 2 = 1 := by
          dsimp only [n]
          rw [Nat.add_mod, Nat.add_mod segStart (2 * j), hStartEven]; simp
        have hnLe : n ≤ endB := (show n ≤ (segIdx + 1) * SEG_W_1E8 by
          dsimp only [n]; rw [hSegStart]; unfold SEG_BITS_1E8 at hjBits; unfold SEG_W_1E8; omega).trans hSegLe
        rw [Bool.eq_false_iff, ne_eq, htb]; simp only [Bool.false_eq_true, false_or, not_exists, not_and]
        constructor
        · intro hno; rw [odd_prime_iff_no_odd_dvd hn3 hnOdd]; intro d hd3 hdOdd hd2 hdvd
          set p := d.minFac; have hpP : p.Prime := Nat.minFac_prime (by omega)
          have hpDvdD : p ∣ d := Nat.minFac_dvd d
          have hpOdd : p % 2 = 1 := by
            by_contra h
            have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
            have := Nat.mod_eq_zero_of_dvd (h2p.trans hpDvdD)
            omega
          have hpSqN : p * p ≤ n := le_trans (Nat.mul_le_mul (Nat.minFac_le (by omega)) (Nat.minFac_le (by omega))) hd2
          exact hno p (hOps.2 p (by have := hpP.two_le; omega) hpOdd hpP (hpSqN.trans hnLe)) hpSqN (hpDvdD.trans hdvd)
        · intro hpr d hd hd2 hdvd
          exact (odd_prime_iff_no_odd_dvd hn3 hnOdd).mp hpr d (hOps.1 d hd).1 (hOps.1 d hd).2.1 hd2 hdvd
      have hWalk := walkTree_sound_chunk (startB := startB) (endB := endB) hDivInit hDivCheck
        depth segStart (buildSegCompMask segStart SEG_BITS_1E8 oddPrimes 0) ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩
        (by rw [hSegStart]; exact hStartLe) hDivStart (by rw [hSegStart, hPowSeg]; nlinarith) hMask (by rw [hSegStart]; exact hInv)
      rwa [show segStart + 2 ^ (leafExp + depth + 1) = (segIdx + 1) * SEG_W_1E8 by rw [hSegStart, hPowSeg]; ring] at hWalk

private theorem runSegments1e8_zero (oddPrimes : List ℕ) (segIdx : ℕ) (st : WalkState) :
    runSegments1e8 oddPrimes 0 segIdx st = st := rfl

private theorem runSegments1e8_succ (oddPrimes : List ℕ) (rem segIdx : ℕ) (st : WalkState) :
    runSegments1e8 oddPrimes (rem + 1) segIdx st =
      runSegments1e8 oddPrimes rem (segIdx + 1) (runOneSegment1e8 oddPrimes segIdx st) := rfl

private theorem runSegments1e8_sound {oddPrimes : List ℕ} {startB endB : ℕ}
    (hOps : OddPrimesGood endB oddPrimes) (rem : ℕ) :
    ∀ (segIdx : ℕ) (st : WalkState),
      startB ≤ segIdx * SEG_W_1E8 →
      (segIdx + rem) * SEG_W_1E8 ≤ endB →
      WalkInvChunk startB endB (segIdx * SEG_W_1E8) st →
      WalkInvChunk startB endB ((segIdx + rem) * SEG_W_1E8) (runSegments1e8 oddPrimes rem segIdx st) := by
  induction rem with
  | zero =>
    intro segIdx st _ _ hInv
    rw [runSegments1e8_zero, Nat.add_zero]
    exact hInv
  | succ rem ih =>
    intro segIdx st hStartLe hLe hInv
    rw [runSegments1e8_succ]
    have h1 := runOneSegment1e8_sound hOps hStartLe (le_trans (Nat.mul_le_mul_right SEG_W_1E8 (by omega)) hLe) hInv
    have hidx : (segIdx + 1 + rem) * SEG_W_1E8 = (segIdx + (rem + 1)) * SEG_W_1E8 := by ring
    have h2 := ih (segIdx + 1) (runOneSegment1e8 oddPrimes segIdx st)
      (hStartLe.trans (Nat.mul_le_mul_right SEG_W_1E8 (by omega))) (by rw [hidx]; exact hLe) h1
    rwa [hidx] at h2

/-- **Master Chunked Soundness Theorem (`checkSieveChunk1e8_sound`)**:
    Given verified input state at `effStart = max INIT_LIM_1E8 (startSeg * SEG_W_1E8)`,
    verified chunk primes `OddPrimesGood endB oddPrimes`, and verified chunk higher prime powers
    `PPValidRange effStart endB ppIn`, a single `decide +kernel` call `checkSieveChunk1e8 ... = true`
    certifies the output state at `endB = (startSeg + numSegs) * SEG_W_1E8` AND unconditionally proves
    `Buthe.PsiBoundOn (max CHECK_FROM_1E8 (startSeg * SEG_W_1E8)) (max CHECK_FROM_1E8 endB)`! -/
theorem checkSieveChunk1e8_sound
    {oddPrimes : List ℕ} {startSeg numSegs : ℕ}
    {psiLoIn psiHiIn lgLoIn lgHiIn psiLoOut psiHiOut lgLoOut lgHiOut : ℕ}
    {ppIn : List PPEntry}
    (hNumPos : 1 ≤ numSegs)
    (hStIn : ChunkStateGood (max INIT_LIM_1E8 (startSeg * SEG_W_1E8)) psiLoIn psiHiIn lgLoIn lgHiIn)
    (hOps : OddPrimesGood ((startSeg + numSegs) * SEG_W_1E8) oddPrimes)
    (hPP : PPValidRange (max INIT_LIM_1E8 (startSeg * SEG_W_1E8)) ((startSeg + numSegs) * SEG_W_1E8) ppIn)
    (hok : checkSieveChunk1e8 oddPrimes startSeg numSegs psiLoIn psiHiIn lgLoIn lgHiIn ppIn
             psiLoOut psiHiOut lgLoOut lgHiOut = true) :
    ChunkStateGood ((startSeg + numSegs) * SEG_W_1E8) psiLoOut psiHiOut lgLoOut lgHiOut ∧
    Buthe.PsiBoundOn (max CHECK_FROM_1E8 (startSeg * SEG_W_1E8))
                     (max CHECK_FROM_1E8 ((startSeg + numSegs) * SEG_W_1E8)) := by
  set startB := startSeg * SEG_W_1E8
  set endB := (startSeg + numSegs) * SEG_W_1E8
  have hEndGeInit : INIT_LIM_1E8 ≤ endB := by dsimp only [endB]; unfold INIT_LIM_1E8 SEG_W_1E8; nlinarith
  have hInv0 : WalkInvChunk startB endB startB ⟨psiLoIn, psiHiIn, lgLoIn, lgHiIn, ppIn, true⟩ := by
    intro _; dsimp only
    refine ⟨hStIn, hPP, fun x hx1 hx2 => ?_⟩
    have hle : max CHECK_FROM_1E8 (max INIT_LIM_1E8 startB) ≤ max CHECK_FROM_1E8 startB := by
      unfold INIT_LIM_1E8 CHECK_FROM_1E8; omega
    have hleR : ((max CHECK_FROM_1E8 (max INIT_LIM_1E8 startB) : ℕ) : ℝ) ≤
        ((max CHECK_FROM_1E8 startB : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  have hRun := runSegments1e8_sound hOps numSegs startSeg ⟨psiLoIn, psiHiIn, lgLoIn, lgHiIn, ppIn, true⟩
    le_rfl le_rfl hInv0
  unfold checkSieveChunk1e8 at hok
  generalize hW : runSegments1e8 oddPrimes numSegs startSeg ⟨psiLoIn, psiHiIn, lgLoIn, lgHiIn, ppIn, true⟩ = w at hRun hok
  cases w with
  | mk pLo pHi lLo lHi ppRem ok =>
    dsimp only at hok
    simp only [Bool.and_eq_true, Nat.beq_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨hokT, _⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have hFinal := hRun hokT
    dsimp only at hFinal
    rw [max_eq_right hEndGeInit] at hFinal
    exact ⟨hFinal.1, hFinal.2.2⟩

end Buthe.Opt.MidRange1e8.SieveSound
