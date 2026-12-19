import Psi094.Stage2.H375N.SincTuring
import Psi094.Q40.Grid

namespace Generated.Psi094.Stage2.H375N.ClosedWindow
open Buthe Buthe.StageTwo Buthe.StageTwo.ZetaWindow Buthe.StageTwo.FastStage2 Buthe.StageTwo.Opt Native Enclosure
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.StageTwo.Opt.AdjacentOSFFTUnion
open Buthe.Opt.OAIRHBridge
open Buthe.Opt.OSFFTSincNarrow Buthe.Opt.OneShotZeroBracket
open Buthe.Opt.Stage2ClosedWindowDemo Buthe.Opt.Stage2TopWindowGlue
open Buthe.Opt.Stage3ExplicitFormula Buthe.Opt.Stage3BandlimitedWeighted Buthe.Opt.Stage3BandlimitedKernel Buthe.Opt.Stage3BandlimitedEndToEnd
open Generated.Psi094.Stage2.H375Q Generated.Psi094.Stage2.H375Q.Core Generated.Psi094.Stage2.H375Q.Phase3 Generated.Psi094.Stage2.H375N.SincTuring
set_option maxRecDepth 262144

private theorem hCore : buildBluesteinCore40 alpha96 cert.K cert.M cert.cIdx = some core :=
  checkBluesteinCore_sound core_ok

private theorem hSieve :
    sieveDirectFull tcNum cert.tShift cert.R beta96 step2Neg du96 maxGap96 invHalfDu48
      cert.ν cert.K halfDu96 = some fullPb := by
  have s0 : sieveDirectSteps tcNum cert.tShift cert.R beta96 step2Neg du96 maxGap96 invHalfDu48
      10 (initSieveState cert.K halfDu96 beta96) = some C0.stOut_0 := by
    rw [eq_of_sieveStateBeq link_init]; exact checkSieveChunkV4_sound C0.chunk_0_ok
  have s1 := sieveDirectSteps_chain s0 (by rw [eq_of_sieveStateBeq link_0_1]; exact checkSieveChunkV4_sound C0.chunk_1_ok)
  have s2 := sieveDirectSteps_chain s1 (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_1_2]; exact checkSieveChunkV4_sound C0.chunk_2_ok)
  have s3 := sieveDirectSteps_chain s2 (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_2_3]; exact checkSieveChunkV4_sound C0.chunk_3_ok)
  have s4 := sieveDirectSteps_chain s3 (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_3_4]; exact checkSieveChunkV4_sound C1.chunk_4_ok)
  have s5 := sieveDirectSteps_chain s4 (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_4_5]; exact checkSieveChunkV4_sound C1.chunk_5_ok)
  have s6 := sieveDirectSteps_chain s5 (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_5_6]; exact checkSieveChunkV4_sound C1.chunk_6_ok)
  have s7 := sieveDirectSteps_chain s6 (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_6_7]; exact checkSieveChunkV4_sound C1.chunk_7_ok)
  have s8 := sieveDirectSteps_chain s7 (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_7_8]; exact checkSieveChunkV4_sound C2.chunk_8_ok)
  have s9 := sieveDirectSteps_chain s8 (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_8_9]; exact checkSieveChunkV4_sound C2.chunk_9_ok)
  have s10 := sieveDirectSteps_chain s9 (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_9_10]; exact checkSieveChunkV4_sound C2.chunk_10_ok)
  have s11 := sieveDirectSteps_chain s10 (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_10_11]; exact checkSieveChunkV4_sound C2.chunk_11_ok)
  exact sieveDirectFull_of_chain (by simpa using s11)
    (by rw [stripChunks_prependChunks, eq_of_sieveStateBeq link_11_fin]; exact checkSieveFinish_sound C2.fin_ok)

private theorem hAnchorLogE : anchor128.logU0.Encloses (Real.log (anchorU0 : ℝ)) := by
  have hu : (anchorU0 : ℝ) = (2 : ℝ) ^ 54 * (3 : ℝ) ^ 9 := by unfold anchorU0; norm_num
  have hsum := F128.add_encloses (by simpa using F128.smul_encloses 54 log2F_encloses)
    (by simpa using F128.smul_encloses 9 log3F_encloses)
  have hl : (54 : ℝ) * Real.log 2 + (9 : ℝ) * Real.log 3 = Real.log (anchorU0 : ℝ) := by
    rw [hu, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; rfl
  rw [hl] at hsum; exact hsum

private theorem hAnchor128Valid : anchor128.Valid := by
  refine ⟨⟨(anchorU0 : ℝ), by unfold anchorU0; norm_num, by simpa [anchor128] using F128.ofInt_encloses anchorU0, ?_, hAnchorLogE⟩⟩
  simpa [anchor128, sfrac_false_div] using F128.ofRat_encloses (b := anchorU0) (by unfold anchorU0; norm_num) false (a := 1)

private theorem hLogNu : logNu128.Encloses (Real.log (cert.ν : ℝ)) := by
  have hνEq : (cert.ν : ℝ) = ((2 : ℝ) ^ 2 * (3 : ℝ) ^ 9) * (1 + sfrac true 739 39366) := by
    unfold sfrac cert; norm_num
  have h1p : (0 : ℝ) < 1 + sfrac true 739 39366 := by unfold sfrac; norm_num
  have hdE := log1p128_encloses (F128.ofRat_encloses (by decide : 0 < 39366) true (a := 739)) logNuDelta_ok
  have hbE := F128.add_encloses (by simpa using F128.smul_encloses 2 log2F_encloses) (by simpa using F128.smul_encloses 9 log3F_encloses)
  have hsum := F128.add_encloses hbE hdE
  have hlog : ((2 : ℝ) * Real.log 2 + (9 : ℝ) * Real.log 3) + Real.log (1 + sfrac true 739 39366) = Real.log (cert.ν : ℝ) := by
    rw [hνEq, Real.log_mul (by positivity) h1p.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; rfl
  rw [hlog] at hsum; exact hsum

private theorem hGridStencils :
    ∀ st ∈ stencils, ∀ (j : Nat) (hj : j < st.2.length),
      ‖cn48Val (st.2[j]'hj) - centeredMainPoly cert.ν (((cert.t0Num : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)) + ((st.1 + j : Nat) : ℝ) * ((cert.hNum : ℝ) / ((2 ^ cert.tShift : Nat) : ℝ)))‖ ≤ (epsGrid48 : ℝ) / Q48R :=
  _root_.Psi094.Interp.Cache.covers_sound (P:=(_root_.Psi094.Interp.Cache.sampleOK cert epsGrid48)) cache_ok
    (_root_.Psi094.Interp.Cache.append (P:=(_root_.Psi094.Interp.Cache.sampleOK cert epsGrid48)) (rs:=cached0 ++ cached1 ++ cached2 ++ cached3 ++ cached4) (ss:=cached5)
    (_root_.Psi094.Interp.Cache.append (P:=(_root_.Psi094.Interp.Cache.sampleOK cert epsGrid48)) (rs:=cached0 ++ cached1 ++ cached2 ++ cached3) (ss:=cached4)
    (_root_.Psi094.Interp.Cache.append (P:=(_root_.Psi094.Interp.Cache.sampleOK cert epsGrid48)) (rs:=cached0 ++ cached1 ++ cached2) (ss:=cached3)
    (_root_.Psi094.Interp.Cache.append (P:=(_root_.Psi094.Interp.Cache.sampleOK cert epsGrid48)) (rs:=cached0 ++ cached1) (ss:=cached2)
    (_root_.Psi094.Interp.Cache.append (P:=(_root_.Psi094.Interp.Cache.sampleOK cert epsGrid48)) (rs:=cached0) (ss:=cached1)
    (_root_.Psi094.Q40.checkGridStencilsOSFFT_sound hLogNu hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) cached0_ok)
    (_root_.Psi094.Q40.checkGridStencilsOSFFT_sound hLogNu hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) cached1_ok))
    (_root_.Psi094.Q40.checkGridStencilsOSFFT_sound hLogNu hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) cached2_ok))
    (_root_.Psi094.Q40.checkGridStencilsOSFFT_sound hLogNu hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) cached3_ok))
    (_root_.Psi094.Q40.checkGridStencilsOSFFT_sound hLogNu hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) cached4_ok))
    (_root_.Psi094.Q40.checkGridStencilsOSFFT_sound hLogNu hCore (_root_.Psi094.Q40.pbSpec_of_sieveDirectFull rfl rfl rfl rfl rfl rfl rfl rfl rfl hSieve) cached5_ok))

private theorem hAllEvenGains :
    ∀ (g : Nat × Nat), g ∈ allEvenRat →
      ∃ t ∈ Set.Ioo ((g.1 : ℝ) / (den : ℝ)) ((g.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  intro g hg
  exact False.elim (List.not_mem_nil hg)

private theorem hAllOddGains :
    ∀ (g : Nat × Nat), g ∈ allOddRat →
      ∃ t ∈ Set.Ioo ((g.1 : ℝ) / (den : ℝ)) ((g.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  intro g hg
  exact False.elim (List.not_mem_nil hg)

private theorem hAllCoarseGains :
    ∀ (g : Nat × Nat), g ∈ allCoarseRat →
      ∃ t ∈ Set.Ioo ((g.1 : ℝ) / (den : ℝ)) ((g.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  intro g hg
  rcases (mergeBracketLists_mem _ _ g).mp hg with h1 | h2
  · exact hAllEvenGains g h1
  · exact hAllOddGains g h2

private theorem hAllFallbackZeros :
    ∀ (p : Nat × Nat), p ∈ allFastRat →
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 :=
  _root_.Psi094.Interp.fallback_sound
    (Psi094.Stage2.Wide.checkSincWindowAnchor_sound hAnchor128Valid hLogNu winAnchor_ok)
    tabs_ok nudges_ok hGridStencils

private theorem hAllCertGains :
    ∀ g ∈ allCertGains,
      ∃ t ∈ Set.Ioo ((g.1 : ℝ) / (den : ℝ)) ((g.2 : ℝ) / (den : ℝ)), riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
  intro g hg
  rcases (mergeBracketLists_mem _ _ g).mp hg with h1 | h2
  · exact hAllCoarseGains g h1
  · exact hAllFallbackZeros g h2

theorem w0_closed :
    ValidWideZeroList 37499999952 37499999968 (w0_band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (37499999952 : ℝ) (37499999968 : ℝ) = w0_band.rows.length ∧
    w0_band.Good den ∧
    gvMidErrConstWeighted ((37500000000 : ℕ) : ℝ) (([w0_band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (4 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 37499999968 3000100000000 := by
  have hCount : ZetaWindow.count (37499999952 : ℝ) (37499999968 : ℝ) ≤ w0_band.rows.length :=
    windowCount_le_of_turingGains (lo := 37499999952) (hi := 37499999968) (den := den)
      (loStartN := 39321599935447040) (hiUpN := 39321599966445569) (nLo := 128376742587) (m := w0_band.rows.length)
      (by unfold den; decide) (by omega) (by unfold den; omega)
      hAnchor128Valid hAnchor128Valid
      (fun st hst g hg => hAllCertGains g (checkStepsGainsSubseq_sound w0_stepsLo_sub_ok st hst g hg))
      (fun st hst g hg => hAllCertGains g (checkStepsGainsSubseq_sound w0_stepsHi_sub_ok st hst g hg))
      w0_turingLo_ok w0_turingHi_ok
  have hHasZero : ∀ p ∈ w0_band.rows,
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)),
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
    intro p hp
    rcases (mergeBracketLists_mem _ _ p).mp hp with hC | hF
    · rcases (mergeBracketLists_mem _ _ p).mp hC with hE | hO
      · exact hAllEvenGains p (checkSubseqPairs_mem w0_even_sub_ok p hE)
      · exact hAllOddGains p (checkSubseqPairs_mem w0_odd_sub_ok p hO)
    · exact hAllFallbackZeros p (checkSubseqPairs_mem w0_fb_sub_ok p hF)
  exact closedStage2Window_of_oneShot_with_band (lo := 37499999952) (hi := 37499999968) (den := den)
    (H := 37500000000) (tMaxNum := 44) (limQ30 := 4) (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (band := w0_band)
    (by unfold den; decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44
    w0_geom_ok hHasZero hCount w0_band_ok w0_q30_ok 3000100000000

theorem w0_closed_q80 :
    let bandS := scaleBand (2 ^ 60) w0_band
    ValidWideZeroList 37499999952 37499999968 (bandS.rows.map (wideBoxOfRat (den * 2 ^ 60))) ∧
    ZetaWindow.count (37499999952 : ℝ) (37499999968 : ℝ) = bandS.rows.length ∧
    bandS.Good (den * 2 ^ 60) ∧
    gvMidErrConstWeighted ((37500000000 : ℕ) : ℝ) (([bandS].flatMap MidErrBand.rows).map (wideBoxOfRat (den * 2 ^ 60))) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (4 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 37499999968 3000100000000 :=
  closedTopWindow_scaleBand (by decide : 0 < 2 ^ 60) w0_closed

theorem w1_closed :
    ValidWideZeroList 37499999968 37499999984 (w1_band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (37499999968 : ℝ) (37499999984 : ℝ) = w1_band.rows.length ∧
    w1_band.Good den ∧
    gvMidErrConstWeighted ((37500000000 : ℕ) : ℝ) (([w1_band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (4 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 37499999984 3000100000000 := by
  have hCount : ZetaWindow.count (37499999968 : ℝ) (37499999984 : ℝ) ≤ w1_band.rows.length :=
    windowCount_le_of_turingGains (lo := 37499999968) (hi := 37499999984) (den := den)
      (loStartN := 39321599953119733) (hiUpN := 39321599983222785) (nLo := 128376742644) (m := w1_band.rows.length)
      (by unfold den; decide) (by omega) (by unfold den; omega)
      hAnchor128Valid hAnchor128Valid
      (fun st hst g hg => hAllCertGains g (checkStepsGainsSubseq_sound w1_stepsLo_sub_ok st hst g hg))
      (fun st hst g hg => hAllCertGains g (checkStepsGainsSubseq_sound w1_stepsHi_sub_ok st hst g hg))
      w1_turingLo_ok w1_turingHi_ok
  have hHasZero : ∀ p ∈ w1_band.rows,
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)),
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
    intro p hp
    rcases (mergeBracketLists_mem _ _ p).mp hp with hC | hF
    · rcases (mergeBracketLists_mem _ _ p).mp hC with hE | hO
      · exact hAllEvenGains p (checkSubseqPairs_mem w1_even_sub_ok p hE)
      · exact hAllOddGains p (checkSubseqPairs_mem w1_odd_sub_ok p hO)
    · exact hAllFallbackZeros p (checkSubseqPairs_mem w1_fb_sub_ok p hF)
  exact closedStage2Window_of_oneShot_with_band (lo := 37499999968) (hi := 37499999984) (den := den)
    (H := 37500000000) (tMaxNum := 44) (limQ30 := 4) (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (band := w1_band)
    (by unfold den; decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44
    w1_geom_ok hHasZero hCount w1_band_ok w1_q30_ok 3000100000000

theorem w1_closed_q80 :
    let bandS := scaleBand (2 ^ 60) w1_band
    ValidWideZeroList 37499999968 37499999984 (bandS.rows.map (wideBoxOfRat (den * 2 ^ 60))) ∧
    ZetaWindow.count (37499999968 : ℝ) (37499999984 : ℝ) = bandS.rows.length ∧
    bandS.Good (den * 2 ^ 60) ∧
    gvMidErrConstWeighted ((37500000000 : ℕ) : ℝ) (([bandS].flatMap MidErrBand.rows).map (wideBoxOfRat (den * 2 ^ 60))) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (4 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 37499999984 3000100000000 :=
  closedTopWindow_scaleBand (by decide : 0 < 2 ^ 60) w1_closed

theorem w2_closed :
    ValidWideZeroList 37499999984 37500000000 (w2_band.rows.map (wideBoxOfRat den)) ∧
    ZetaWindow.count (37499999984 : ℝ) (37500000000 : ℝ) = w2_band.rows.length ∧
    w2_band.Good den ∧
    gvMidErrConstWeighted ((37500000000 : ℕ) : ℝ) (([w2_band].flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (4 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 37500000000 3000100000000 := by
  have hCount : ZetaWindow.count (37499999984 : ℝ) (37500000000 : ℝ) ≤ w2_band.rows.length :=
    windowCount_le_of_turingGains (lo := 37499999984) (hi := 37500000000) (den := den)
      (loStartN := 39321599968471462) (hiUpN := 39321600000000001) (nLo := 128376742702) (m := w2_band.rows.length)
      (by unfold den; decide) (by omega) (by unfold den; omega)
      hAnchor128Valid hAnchor128Valid
      (fun st hst g hg => hAllCertGains g (checkStepsGainsSubseq_sound w2_stepsLo_sub_ok st hst g hg))
      (fun st hst g hg => hAllCertGains g (checkStepsGainsSubseq_sound w2_stepsHi_sub_ok st hst g hg))
      w2_turingLo_ok w2_turingHi_ok
  have hHasZero : ∀ p ∈ w2_band.rows,
      ∃ t ∈ Set.Ioo ((p.1 : ℝ) / (den : ℝ)) ((p.2 : ℝ) / (den : ℝ)),
        riemannZeta (1 / 2 + Complex.I * (t : ℂ)) = 0 := by
    intro p hp
    rcases (mergeBracketLists_mem _ _ p).mp hp with hC | hF
    · rcases (mergeBracketLists_mem _ _ p).mp hC with hE | hO
      · exact hAllEvenGains p (checkSubseqPairs_mem w2_even_sub_ok p hE)
      · exact hAllOddGains p (checkSubseqPairs_mem w2_odd_sub_ok p hO)
    · exact hAllFallbackZeros p (checkSubseqPairs_mem w2_fb_sub_ok p hF)
  exact closedStage2Window_of_oneShot_with_band (lo := 37499999984) (hi := 37500000000) (den := den)
    (H := 37500000000) (tMaxNum := 44) (limQ30 := 4) (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (band := w2_band)
    (by unfold den; decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44
    w2_geom_ok hHasZero hCount w2_band_ok w2_q30_ok 3000100000000

theorem w2_closed_q80 :
    let bandS := scaleBand (2 ^ 60) w2_band
    ValidWideZeroList 37499999984 37500000000 (bandS.rows.map (wideBoxOfRat (den * 2 ^ 60))) ∧
    ZetaWindow.count (37499999984 : ℝ) (37500000000 : ℝ) = bandS.rows.length ∧
    bandS.Good (den * 2 ^ 60) ∧
    gvMidErrConstWeighted ((37500000000 : ℕ) : ℝ) (([bandS].flatMap MidErrBand.rows).map (wideBoxOfRat (den * 2 ^ 60))) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (4 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 37500000000 3000100000000 :=
  closedTopWindow_scaleBand (by decide : 0 < 2 ^ 60) w2_closed

theorem chain_glue_1 :
    ValidWideZeroList 37499999952 37499999984 ((([w0_band] ++ [w1_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) ∧
    ZetaWindow.count (37499999952 : ℝ) (37499999984 : ℝ) = (([w0_band] ++ [w1_band]).flatMap MidErrBand.rows).length ∧
    (∀ b ∈ [w0_band] ++ [w1_band], b.Good den) ∧
    gvMidErrConstWeighted ((37500000000 : ℕ) : ℝ) ((([w0_band] ++ [w1_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (8 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 37499999984 3000100000000 :=
  closedTopWindow_append (lo := 37499999952) (mid := 37499999968) (hi := 37499999984) (den := den)
    (H := 37500000000) (tMaxNum := 44) (limQ30 := 8) (tailHeight := 3000100000000)
    (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (bs1 := [w0_band]) (bs2 := [w1_band])
    (by unfold den; decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44
    (by omega) (by omega)
    (by simpa using w0_closed.1) (by simpa using w1_closed.1) (by simpa using w0_closed.2.1) (by simpa using w1_closed.2.1) (fun b hb => by simpa [List.mem_singleton.mp hb] using w0_closed.2.2.1) (fun b hb => by simpa [List.mem_singleton.mp hb] using w1_closed.2.2.1)
    chain_1_seam1_ok chain_1_seam2_ok chain_1_mid_ok

theorem multiwindow_batch_closed :
    ValidWideZeroList 37499999952 37500000000 ((([w0_band] ++ [w1_band] ++ [w2_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) ∧
    ZetaWindow.count (37499999952 : ℝ) (37500000000 : ℝ) = (([w0_band] ++ [w1_band] ++ [w2_band]).flatMap MidErrBand.rows).length ∧
    (∀ b ∈ [w0_band] ++ [w1_band] ++ [w2_band], b.Good den) ∧
    gvMidErrConstWeighted ((37500000000 : ℕ) : ℝ) ((([w0_band] ++ [w1_band] ++ [w2_band]).flatMap MidErrBand.rows).map (wideBoxOfRat den)) (Real.log ((10 ^ 19 : ℕ) : ℝ)) ≤ (12 : ℝ) / (2 : ℝ) ^ 30 ∧
    Buthe.CriticalLineOn 37500000000 3000100000000 :=
  closedTopWindow_append (lo := 37499999952) (mid := 37499999984) (hi := 37500000000) (den := den)
    (H := 37500000000) (tMaxNum := 44) (limQ30 := 12) (tailHeight := 3000100000000)
    (Tmax := Real.log ((10 ^ 19 : ℕ) : ℝ)) (bs1 := [w0_band] ++ [w1_band]) (bs2 := [w2_band])
    (by unfold den; decide) (by decide) (Real.log_nonneg (by norm_num)) log_1e19_le_44
    (by omega) (by omega)
    chain_glue_1.1 (by simpa using w2_closed.1) chain_glue_1.2.1 (by simpa using w2_closed.2.1) chain_glue_1.2.2.1 (fun b hb => by simpa [List.mem_singleton.mp hb] using w2_closed.2.2.1)
    chain_2_seam1_ok chain_2_seam2_ok chain_2_mid_ok

#print axioms multiwindow_batch_closed
end Generated.Psi094.Stage2.H375N.ClosedWindow
