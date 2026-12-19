import Psi094.Q40.Pack
import Psi094.Q40.Chain

namespace Psi094.Q40
open Complex Finset Native Enclosure Zeta.RiemannSiegel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.OSKroneckerQ40 (Q40R Q40R_pos Q80R)
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 0

open Buthe.StageTwo.Opt.OSChunked (directFreqEntry)
open Buthe.StageTwo.Opt.OSChunkedBridge (directFreqEntry_spec)
private theorem sieveDirectSteps_spec {tcNum tShift R beta96 K du96 maxGap96 invHalfDu48 ν : Nat}
    {tcR halfDuR : ℝ} {step2Neg : CN48}
    (hR : R ≤ 8) (hK1 : 1 ≤ K) (hKLe : K ≤ 65536) (hνLe : ν ≤ 80000)
    (hbeta : beta96 ≤ 2 ^ 99)
    (htcEq : tcR = (tcNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)) (htcLe : tcR ≤ 40000000001)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R)
    (hduEq : du96 = 2 * (du96 / 2))
    (hduR : (du96 : ℝ) / Q96R = 2 * halfDuR)
    (hhdEq : halfDuR = ((du96 / 2 : Nat) : ℝ) / Q96R)
    (hduLb : 2 ^ 77 ≤ du96 / 2) (hduUb : du96 / 2 ≤ 2 ^ 98)
    (hgap : maxGap96 ≤ du96 / 2 + (du96 / 2) / 1024)
    (hinvDef : invHalfDu48 = Nat.div (Nat.shiftLeft 1 144) (du96 / 2)) :
    ∀ (count : Nat) (st : SieveState) (bins : Nat → Finset Nat) (curNs : Finset Nat) (stOut : SieveState),
      1 ≤ st.n → st.n + count = ν + 1 →
      (2 ≤ st.n → |((st.prevLg : ℝ) / Q96R) - Real.log ((st.n - 1 : Nat) : ℝ)| ≤ 64 * ((st.n - 2 : Nat) : ℝ) / Q96R) →
      st.pb.kIdx + st.kRem + 1 = K →
      st.uk96 = du96 / 2 + st.pb.kIdx * du96 →
      (st.nonempty = false → curNs = ∅) →
      (∀ k < st.pb.kIdx, ∀ m ∈ bins k, 1 ≤ m ∧ m < st.n) →
      (∀ m ∈ curNs, 1 ≤ m ∧ m < st.n) →
      (∀ k < st.pb.kIdx, ∀ m ∈ bins k,
        |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
          (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) →
      (∀ m ∈ curNs,
        |Real.log m - (halfDuR + (st.pb.kIdx : ℝ) * (2 * halfDuR))| ≤
          (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) →
      (∀ k1 < st.pb.kIdx, ∀ k2 < st.pb.kIdx, k1 ≠ k2 → Disjoint (bins k1) (bins k2)) →
      (∀ k < st.pb.kIdx, Disjoint (bins k) curNs) →
      (∀ m, 1 ≤ m → m < st.n → m ∈ curNs ∨ ∃ k < st.pb.kIdx, m ∈ bins k) →
      st.cur.Good tcR halfDuR (halfDuR + (st.pb.kIdx : ℝ) * (2 * halfDuR)) R curNs →
      st.pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R bins →
      sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 count st = some stOut →
      ∃ (binsOut : Nat → Finset Nat) (curNsOut : Finset Nat),
        stOut.n = ν + 1 ∧
        stOut.pb.kIdx + stOut.kRem + 1 = K ∧
        (stOut.nonempty = false → curNsOut = ∅) ∧
        (∀ k < stOut.pb.kIdx, ∀ m ∈ binsOut k, 1 ≤ m ∧ m ≤ ν) ∧
        (∀ m ∈ curNsOut, 1 ≤ m ∧ m ≤ ν) ∧
        (∀ k < stOut.pb.kIdx, ∀ m ∈ binsOut k,
          |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
            (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ m ∈ curNsOut,
          |Real.log m - (halfDuR + (stOut.pb.kIdx : ℝ) * (2 * halfDuR))| ≤
            (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
        (∀ k1 < stOut.pb.kIdx, ∀ k2 < stOut.pb.kIdx, k1 ≠ k2 → Disjoint (binsOut k1) (binsOut k2)) ∧
        (∀ k < stOut.pb.kIdx, Disjoint (binsOut k) curNsOut) ∧
        (∀ m, 1 ≤ m → m ≤ ν → m ∈ curNsOut ∨ ∃ k < stOut.pb.kIdx, m ∈ binsOut k) ∧
        stOut.cur.Good tcR halfDuR (halfDuR + (stOut.pb.kIdx : ℝ) * (2 * halfDuR)) R curNsOut ∧
        stOut.pb.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R binsOut := by
  have htc0 : 0 ≤ tcR := by rw [htcEq]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  intro count
  induction count with
  | zero =>
    intro st bins curNs stOut hn1 hnSum _ hkSum _ hne0 hbinsB hcurB hbinsG hcurG hdisj hdisjC hcov hcur hpb h
    unfold sieveDirectSteps at h
    injection h with hEq; subst hEq
    have hnEq : st.n = ν + 1 := by omega
    exact ⟨bins, curNs, hnEq, hkSum, hne0,
      fun k hk m hm => by have := hbinsB k hk m hm; omega,
      fun m hm => by have := hcurB m hm; omega,
      hbinsG, hcurG, hdisj, hdisjC,
      fun m hm1 hmLe => hcov m hm1 (by omega), hcur, hpb⟩
  | succ count ih =>
    intro st bins curNs stOut hn1 hnSum hprev hkSum huk hne0 hbinsB hcurB hbinsG hcurG hdisj hdisjC hcov hcur hpb h
    unfold sieveDirectSteps at h
    dsimp only at h
    set e := directFreqEntry tcNum tShift st.n st.prevLg
    have hnLe : st.n ≤ 80000 := by omega
    have heV := directFreqEntry_spec hn1 hnLe htcEq htcLe hprev
    cases hadv : advanceBinPack40 du96 maxGap96 R beta96 step2Neg e.lg st.kRem st.uk96 st.nonempty st.cur st.pb with
    | none => rw [hadv] at h; cases h
    | some t =>
      rcases t with ⟨kRem', uk96', ne', cur', pb'⟩
      rw [hadv] at h; dsimp only at h
      have hcurLe : ∀ m ∈ curNs, m ≤ 80000 := fun m hm => by have := hcurB m hm; omega
      have hcurCard : curNs.card ≤ 80000 := by
        have hsub : curNs ⊆ Finset.Icc 1 ν := fun m hm =>
          Finset.mem_Icc.mpr ⟨(hcurB m hm).1, by have := (hcurB m hm).2; omega⟩
        exact (Finset.card_le_card hsub).trans (by simp; omega)
      obtain ⟨bins', curNs', hleIdx, hkSum', huk', hgap1, hgap2, hsameB, hcases, hcur', hpb'⟩ :=
        advanceBinPack_spec40 hR hKLe hbeta htc0 htcLe hstep hduEq hduR
          e.lg st.kRem st.uk96 st.nonempty st.cur st.pb bins curNs kRem' uk96' ne' cur' pb'
          hkSum huk hne0 hcurLe hcurCard hcur hpb hadv
      have hbinsB' : ∀ k < pb'.kIdx, ∀ m ∈ bins' k, 1 ≤ m ∧ m < st.n + 1 := by
        intro k hk m hm
        rcases hcases with ⟨heq, _⟩ | ⟨hlt, hbp, hem, _⟩
        · rw [hsameB k (by omega)] at hm; have := hbinsB k (by omega) m hm; omega
        · by_cases hk1 : k < st.pb.kIdx
          · rw [hsameB k hk1] at hm; have := hbinsB k hk1 m hm; omega
          · by_cases hk2 : k = st.pb.kIdx
            · rw [hk2, hbp] at hm; have := hcurB m hm; omega
            · rw [hem k (by omega) hk] at hm; simp at hm
      have hcurB' : ∀ m ∈ curNs', 1 ≤ m ∧ m < st.n := by
        intro m hm
        rcases hcases with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact hcurB m hm
        · simp at hm
      have hnNotMem : st.n ∉ curNs' := fun hm => by have := (hcurB' st.n hm).2; omega
      have hcurLe' : ∀ m ∈ curNs', m ≤ 80000 := fun m hm => by have := hcurB' m hm; omega
      have hcurCard' : curNs'.card ≤ 80000 := by
        have hsub : curNs' ⊆ Finset.Icc 1 ν := fun m hm =>
          Finset.mem_Icc.mpr ⟨(hcurB' m hm).1, by have := (hcurB' m hm).2; omega⟩
        exact (Finset.card_le_card hsub).trans (by simp; omega)
      have hsumIns : ∑ m ∈ insert st.n curNs', (1 : ℝ) / Real.sqrt m ≤ 570 := by
        have hsub : insert st.n curNs' ⊆ Finset.Icc 1 ν := by
          intro m hm; rcases Finset.mem_insert.mp hm with rfl | hmem
          · exact Finset.mem_Icc.mpr ⟨hn1, by omega⟩
          · exact Finset.mem_Icc.mpr ⟨(hcurB' m hmem).1, by have := (hcurB' m hmem).2; omega⟩
        have h1 : ∑ m ∈ insert st.n curNs', (1 : ℝ) / Real.sqrt m ≤ ∑ m ∈ Finset.Icc 1 ν, (1 : ℝ) / Real.sqrt m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)
        have h2 := sum_inv_sqrt_le ν
        have hsq : Real.sqrt ν ≤ 285 := by
          have hνR : (ν : ℝ) ≤ 80000 := by exact_mod_cast hνLe
          have hν2 : (ν : ℝ) ≤ 285 ^ 2 := by linarith
          exact (Real.sqrt_le_sqrt hν2).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 285)])
        linarith
      have hukR : (uk96' : ℝ) / Q96R = halfDuR + (pb'.kIdx : ℝ) * (2 * halfDuR) := by
        rw [huk', Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc, hduR, hhdEq]
      have hxA := x48_bin_approx hduLb hduUb hgap hnLe heV.2.1 hgap1 hgap2
      rw [← hinvDef, ← hhdEq, hukR] at hxA
      set x48 :=
        if Nat.ble uk96' e.lg then
          Nat.add B48 (Nat.shiftRight (Nat.mul (Nat.sub e.lg uk96') invHalfDu48) 96)
        else
          Nat.sub B48 (Nat.shiftRight (Nat.mul (Nat.sub uk96' e.lg) invHalfDu48) 96)
      have hcur'' := binAcc8_addTerm_good hR hn1 hnLe hnNotMem htc0 htcLe hcurLe' hcurCard' hsumIns
        rfl hxA.1 hxA.2 heV.2.2 hcur'
      set stNext : SieveState :=
        { n := Nat.add st.n 1, prevLg := e.lg, kRem := kRem', uk96 := uk96',
          nonempty := true, cur := cur'.addTerm R x48 e.rot, pb := pb' }
      have hdisj' : ∀ k1 < pb'.kIdx, ∀ k2 < pb'.kIdx, k1 ≠ k2 → Disjoint (bins' k1) (bins' k2) := by
        intro k1 hk1 k2 hk2 hne
        rcases hcases with ⟨heq, _⟩ | ⟨hlt, hbp, hem, _⟩
        · rw [hsameB k1 (by omega), hsameB k2 (by omega)]; exact hdisj k1 (by omega) k2 (by omega) hne
        · by_cases h1 : k1 < st.pb.kIdx
          · by_cases h2 : k2 < st.pb.kIdx
            · rw [hsameB k1 h1, hsameB k2 h2]; exact hdisj k1 h1 k2 h2 hne
            · by_cases h2e : k2 = st.pb.kIdx
              · rw [hsameB k1 h1, h2e, hbp]; exact hdisjC k1 h1
              · rw [hem k2 (by omega) hk2]; simp
          · by_cases h1e : k1 = st.pb.kIdx
            · by_cases h2 : k2 < st.pb.kIdx
              · rw [h1e, hbp, hsameB k2 h2]; exact (hdisjC k2 h2).symm
              · by_cases h2e : k2 = st.pb.kIdx
                · omega
                · rw [hem k2 (by omega) hk2]; simp
            · rw [hem k1 (by omega) hk1]; simp
      have hdisjC' : ∀ k < pb'.kIdx, Disjoint (bins' k) (insert st.n curNs') := by
        intro k hk
        rw [Finset.disjoint_insert_right]
        refine ⟨fun hm => ?_, ?_⟩
        · rcases hcases with ⟨heq, _⟩ | ⟨hlt, hbp, hem, _⟩
          · rw [hsameB k (by omega)] at hm; have := (hbinsB k (by omega) st.n hm).2; omega
          · by_cases h1 : k < st.pb.kIdx
            · rw [hsameB k h1] at hm; have := (hbinsB k h1 st.n hm).2; omega
            · by_cases h1e : k = st.pb.kIdx
              · rw [h1e, hbp] at hm; have := (hcurB st.n hm).2; omega
              · rw [hem k (by omega) hk] at hm; simp at hm
        · rcases hcases with ⟨heq, rfl⟩ | ⟨_, _, _, rfl⟩
          · rw [hsameB k (by omega)]; exact hdisjC k (by omega)
          · simp
      have hcov' : ∀ m, 1 ≤ m → m < st.n + 1 → m ∈ insert st.n curNs' ∨ ∃ k < pb'.kIdx, m ∈ bins' k := by
        intro m hm1 hmLt
        by_cases hmn : m = st.n
        · exact .inl (by rw [hmn]; exact Finset.mem_insert_self st.n curNs')
        · rcases hcov m hm1 (by omega) with hmC | ⟨k, hk, hmk⟩
          · rcases hcases with ⟨_, rfl⟩ | ⟨hlt, hbp, _, _⟩
            · exact .inl (Finset.mem_insert_of_mem hmC)
            · exact .inr ⟨st.pb.kIdx, hlt, by rw [hbp]; exact hmC⟩
          · exact .inr ⟨k, by omega, by rw [hsameB k hk]; exact hmk⟩
      have hbinsG' : ∀ k < pb'.kIdx, ∀ m ∈ bins' k,
          |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
            (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R := by
        intro k hk m hm
        rcases hcases with ⟨heq, _⟩ | ⟨hlt, hbp, hem, _⟩
        · rw [hsameB k (by omega)] at hm; exact hbinsG k (by omega) m hm
        · by_cases hk1 : k < st.pb.kIdx
          · rw [hsameB k hk1] at hm; exact hbinsG k hk1 m hm
          · by_cases hk2 : k = st.pb.kIdx
            · rw [hk2, hbp] at hm; rw [hk2]; exact hcurG m hm
            · rw [hem k (by omega) hk] at hm; simp at hm
      have hcurG' : ∀ m ∈ insert st.n curNs',
          |Real.log m - (halfDuR + (pb'.kIdx : ℝ) * (2 * halfDuR))| ≤
            (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R := by
        intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hmem
        · rw [← hukR]
          have hlgUk : |(e.lg : ℝ) / Q96R - (uk96' : ℝ) / Q96R| ≤ (maxGap96 : ℝ) / Q96R := by
            rw [← sub_div, abs_div, abs_of_pos Q96R_pos]
            refine div_le_div_of_nonneg_right ?_ Q96R_pos.le
            rw [abs_le]
            have h1 : (e.lg : ℝ) ≤ (uk96' : ℝ) + (maxGap96 : ℝ) := by exact_mod_cast hgap1
            have h2 : (uk96' : ℝ) ≤ (e.lg : ℝ) + (maxGap96 : ℝ) := by exact_mod_cast hgap2
            constructor <;> linarith
          have hlgErr : |Real.log st.n - (e.lg : ℝ) / Q96R| ≤ 64 * ((st.n - 1 : Nat) : ℝ) / Q96R := by
            rw [abs_sub_comm]; exact heV.2.1
          calc |Real.log st.n - (uk96' : ℝ) / Q96R|
              ≤ |Real.log st.n - (e.lg : ℝ) / Q96R| + |(e.lg : ℝ) / Q96R - (uk96' : ℝ) / Q96R| := abs_sub_le _ _ _
            _ ≤ 64 * ((st.n - 1 : Nat) : ℝ) / Q96R + (maxGap96 : ℝ) / Q96R := add_le_add hlgErr hlgUk
            _ = (maxGap96 : ℝ) / Q96R + 64 * ((st.n - 1 : Nat) : ℝ) / Q96R := add_comm _ _
        · rcases hcases with ⟨heq, rfl⟩ | ⟨_, _, _, rfl⟩
          · rw [heq]; exact hcurG m hmem
          · simp at hmem
      exact ih stNext bins' (insert st.n curNs') stOut
        (by dsimp only [stNext]; rw [nat_add_eq]; omega)
        (by dsimp only [stNext]; rw [nat_add_eq]; omega)
        (fun _ => by dsimp only [stNext]; simpa [nat_add_eq] using heV.2.1)
        hkSum' huk' (by simp [stNext])
        (by dsimp only [stNext]; intro k hk m hm; rw [nat_add_eq]; exact hbinsB' k hk m hm)
        (fun m hm => by
          dsimp only [stNext]; rw [nat_add_eq]
          rcases Finset.mem_insert.mp hm with rfl | hmem
          · exact ⟨hn1, by omega⟩
          · have := hcurB' m hmem; omega)
        hbinsG' hcurG' hdisj' hdisjC'
        (fun m hm1 hmLt => by dsimp only [stNext] at hmLt; rw [nat_add_eq] at hmLt; exact hcov' m hm1 hmLt)
        hcur'' hpb' h

/-- Soundness of monolithic `sieveDirectFull`: produces the exact bin partition + `pbOut.Good`
    invariant required by `OSBridge.checkOSWindowFromPB_sound`! -/
theorem sieveDirectFull_spec {tcNum tShift R beta96 K du96 maxGap96 invHalfDu48 ν halfDu96 : Nat}
    {tcR halfDuR : ℝ} {step2Neg : CN48} {pbOut : PackBundle40}
    (hR : R ≤ 8) (hK1 : 1 ≤ K) (hKLe : K ≤ 65536) (hν1 : 1 ≤ ν) (hνLe : ν ≤ 80000)
    (hbeta : beta96 ≤ 2 ^ 99)
    (htcEq : tcR = (tcNum : ℝ) / ((2 ^ tShift : Nat) : ℝ)) (htcLe : tcR ≤ 40000000001)
    (hstep : ‖cn48Val step2Neg - expI (-2 * ((beta96 : ℝ) / Q96R))‖ ≤ 320 / Q48R)
    (hduEq : du96 = 2 * (du96 / 2))
    (hhalfEq : halfDu96 = du96 / 2)
    (hduR : (du96 : ℝ) / Q96R = 2 * halfDuR)
    (hhdEq : halfDuR = ((du96 / 2 : Nat) : ℝ) / Q96R)
    (hduLb : 2 ^ 77 ≤ du96 / 2) (hduUb : du96 / 2 ≤ 2 ^ 98)
    (hgap : maxGap96 ≤ du96 / 2 + (du96 / 2) / 1024)
    (hinvDef : invHalfDu48 = Nat.div (Nat.shiftLeft 1 144) (du96 / 2))
    (hFull : sieveDirectFull tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 ν K halfDu96 = some pbOut) :
    ∃ binsOut : Nat → Finset Nat,
      pbOut.kIdx = K ∧
      (∀ k < K, ∀ m ∈ binsOut k, 1 ≤ m ∧ m ≤ ν) ∧
      (∀ k < K, ∀ m ∈ binsOut k,
        |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
          (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R) ∧
      (∀ k1 < K, ∀ k2 < K, k1 ≠ k2 → Disjoint (binsOut k1) (binsOut k2)) ∧
      (∀ m, 1 ≤ m → m ≤ ν → ∃ k < K, m ∈ binsOut k) ∧
      pbOut.Good tcR halfDuR ((beta96 : ℝ) / Q96R) R binsOut := by
  have htc0 : 0 ≤ tcR := by rw [htcEq]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold sieveDirectFull at hFull
  cases hSt : sieveDirectSteps tcNum tShift R beta96 step2Neg du96 maxGap96 invHalfDu48 ν
      (initSieveState K halfDu96 beta96) with
  | none => rw [hSt] at hFull; cases hFull
  | some stEnd =>
    rw [hSt] at hFull
    obtain ⟨bins, curNs, _, hkSum, hne0, hbinsB, hcurB, hbinsG, hcurG, hdisj, hdisjC, hcov, hcur, hpb⟩ :=
      sieveDirectSteps_spec hR hK1 hKLe hνLe hbeta htcEq htcLe hstep hduEq hduR hhdEq hduLb hduUb hgap hinvDef
        ν (initSieveState K halfDu96 beta96) (fun _ => ∅) ∅ stEnd
        le_rfl (by simp [initSieveState]; omega) (fun h => by simp [initSieveState] at h)
        (by simp [initSieveState, PackBundle40.init, nat_sub_eq]; omega)
        (by simp [initSieveState, PackBundle40.init, hhalfEq]) (fun _ => rfl)
        (by simp [initSieveState, PackBundle40.init]) (by simp)
        (by simp [initSieveState, PackBundle40.init]) (by simp)
        (by simp [initSieveState, PackBundle40.init]) (by simp [initSieveState, PackBundle40.init])
        (fun _ h1 h2 => by simp [initSieveState] at h2; omega)
        ⟨by simp [initSieveState], by simp [initSieveState],
          fun _ _ => by simp [initSieveState, BinAcc8.getR_zero, cn48Val_zero, binTarget, binSieveErr]⟩
        (packBundle_init_good40 hbeta (fun _ => ∅)) hSt
    have hcurLe : ∀ m ∈ curNs, m ≤ 80000 := fun m hm => by have := hcurB m hm; omega
    have hcurCard : curNs.card ≤ 80000 := by
      have hsub : curNs ⊆ Finset.Icc 1 ν := fun m hm =>
        Finset.mem_Icc.mpr ⟨(hcurB m hm).1, (hcurB m hm).2⟩
      exact (Finset.card_le_card hsub).trans (by simp; omega)
    let binsOut : Nat → Finset Nat := fun k =>
      if k < stEnd.pb.kIdx then bins k else if k = stEnd.pb.kIdx then curNs else ∅
    have hbinsBOut : ∀ k < K, ∀ m ∈ binsOut k, 1 ≤ m ∧ m ≤ ν := by
      intro k _ m hm; dsimp only [binsOut] at hm
      split_ifs at hm with h1 h2
      · exact hbinsB k h1 m hm
      · exact hcurB m hm
      · simp at hm
    have hbinsGOut : ∀ k < K, ∀ m ∈ binsOut k,
        |Real.log m - (halfDuR + (k : ℝ) * (2 * halfDuR))| ≤
          (maxGap96 : ℝ) / Q96R + 64 * ((m - 1 : Nat) : ℝ) / Q96R := by
      intro k _ m hm; dsimp only [binsOut] at hm
      split_ifs at hm with h1 h2
      · exact hbinsG k h1 m hm
      · rw [h2]; exact hcurG m hm
      · simp at hm
    have hdisjOut : ∀ k1 < K, ∀ k2 < K, k1 ≠ k2 → Disjoint (binsOut k1) (binsOut k2) := by
      intro k1 _ k2 _ hne; dsimp only [binsOut]
      by_cases h1 : k1 < stEnd.pb.kIdx
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k2 < stEnd.pb.kIdx
        · simp only [h2, ↓reduceIte]; exact hdisj k1 h1 k2 h2 hne
        · by_cases h2e : k2 = stEnd.pb.kIdx
          · simp only [h2, h2e, lt_irrefl, ↓reduceIte]; exact hdisjC k1 h1
          · simp only [h2, h2e, ↓reduceIte, Finset.disjoint_empty_right]
      · by_cases h1e : k1 = stEnd.pb.kIdx
        · simp only [h1, h1e, lt_irrefl, ↓reduceIte]
          by_cases h2 : k2 < stEnd.pb.kIdx
          · simp only [h2, ↓reduceIte]; exact (hdisjC k2 h2).symm
          · by_cases h2e : k2 = stEnd.pb.kIdx
            · exact (hne (h1e.trans h2e.symm)).elim
            · simp only [h2, h2e, ↓reduceIte, Finset.disjoint_empty_right]
        · simp only [h1, h1e, ↓reduceIte, Finset.disjoint_empty_left]
    have hcovOut : ∀ m, 1 ≤ m → m ≤ ν → ∃ k < K, m ∈ binsOut k := by
      intro m hm1 hmLe
      rcases hcov m hm1 hmLe with hmC | ⟨k, hk, hmk⟩
      · exact ⟨stEnd.pb.kIdx, by omega, by simp [binsOut, hmC]⟩
      · exact ⟨k, by omega, by simp [binsOut, hk, hmk]⟩
    unfold sieveDirectFinish at hFull
    by_cases hne : stEnd.nonempty = true
    · simp only [hne, ite_true] at hFull
      cases hcom : stEnd.pb.commitBin R beta96 step2Neg stEnd.cur with
      | none => rw [hcom] at hFull; cases hFull
      | some pb1 =>
        rw [hcom] at hFull; injection hFull with hEq; subst hEq
        have ⟨hk1, hpb1⟩ := packBundle_commitBin_good40 (bins' := binsOut) hR hbeta (by omega) htc0 htcLe hstep hpb
          (fun k hk => by simp [binsOut, hk])
          (by simpa [binsOut] using hcurLe) (by simpa [binsOut] using hcurCard)
          (by simpa [binsOut] using hcur) hcom
        have ⟨hk2, hpb2⟩ := padZeroBundles_good40 hR hbeta hstep stEnd.kRem binsOut pb1 (by omega)
          (fun k hlo _ => by simp [binsOut, show ¬(k < stEnd.pb.kIdx) by omega, show k ≠ stEnd.pb.kIdx by omega]) hpb1
        exact ⟨binsOut, by omega, hbinsBOut, hbinsGOut, hdisjOut, hcovOut, hpb2⟩
    · have hneF : stEnd.nonempty = false := Bool.eq_false_iff.mpr hne
      simp only [hneF, Bool.false_eq_true, ite_false] at hFull
      injection hFull with hEq; subst hEq
      have hcurE : curNs = ∅ := hne0 hneF
      have ⟨hk1, hpb1⟩ := packBundle_commitZero_good40 (bins' := binsOut) hR hbeta (by omega) hstep hpb
        (fun k hk => by simp [binsOut, hk]) (by simp [binsOut, hcurE])
      have ⟨hk2, hpb2⟩ := padZeroBundles_good40 hR hbeta hstep stEnd.kRem binsOut
        (stEnd.pb.commitZero R beta96 step2Neg) (by omega)
        (fun k hlo _ => by simp [binsOut, show ¬(k < stEnd.pb.kIdx) by omega, show k ≠ stEnd.pb.kIdx by omega]) hpb1
      exact ⟨binsOut, by omega, hbinsBOut, hbinsGOut, hdisjOut, hcovOut, hpb2⟩

#print axioms sieveDirectFull_spec

end Psi094.Q40
