import Opt.Stage3BandlimitedWeighted

namespace Psi094.Tail
open Complex Real MeasureTheory Filter Set Topology ArithmeticFunction Buthe
open Buthe.Opt.Stage3Perron Buthe.Opt.Stage3ContourBounds Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage3Bandlimited Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain Buthe.Opt.Stage3BandlimitedCert
open Buthe.Opt.OAIRHBridge OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Real
open Buthe.Opt.Stage3BandlimitedWeighted

set_option maxHeartbeats 0
noncomputable section

lemma ncard_Ioo_eq_N {T : ℝ} (hT : 0 < T) :
    ({i : RiemannXiZerosIndex | 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < T}.ncard : ℝ) =
      riemannZeta.N T := by
  classical
  set S_I : Set RiemannXiZerosIndex :=
    {i : RiemannXiZerosIndex | 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < T}
  have hS_sub : S_I ⊆ {i : RiemannXiZerosIndex | ‖riemannXiZeros i‖ ≤ T + 1} := by
    intro i hi
    calc ‖riemannXiZeros i‖ ≤ |(riemannXiZeros i).re| + |(riemannXiZeros i).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = 1 / 2 + (riemannXiZeros i).im := by
          rw [riemannXiZeros_re_eq_half i, abs_of_pos (by norm_num), abs_of_pos hi.1]
      _ ≤ T + 1 := by linarith [hi.2]
  have hS_fin : S_I.Finite := (finite_setOf_norm_riemannXiZeros_le (T + 1)).subset hS_sub
  set I_T : Finset RiemannXiZerosIndex := hS_fin.toFinset
  set Z_T : Finset ℂ := I_T.image riemannXiZeros
  have hmem_I : ∀ i, i ∈ I_T ↔ 0 < (riemannXiZeros i).im ∧ (riemannXiZeros i).im < T := fun i => by
    simp [I_T, S_I]
  have hmem_Z : ∀ z : ℂ, z ∈ Z_T ↔
      riemannXi z = 0 ∧ z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) T := by
    intro z
    simp only [Z_T, Finset.mem_image, hmem_I, Set.mem_Ioo]
    constructor
    · rintro ⟨i, ⟨h0, h1⟩, rfl⟩
      exact ⟨riemannXiZeros_eq_zero i,
        ⟨riemannXiZeros_re_pos i, riemannXiZeros_re_lt_one i⟩, ⟨h0, h1⟩⟩
    · rintro ⟨hξ, _, ⟨h0, h1⟩⟩
      have hord_pos : 0 < (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
        rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi]
        simp only [Int.toNat_natCast]
        have hne0 : analyticOrderAt riemannXi z ≠ 0 :=
          ((analyticOnNhd_riemannXi z (Set.mem_univ _)).analyticOrderAt_ne_zero).mpr hξ
        have hnetop : analyticOrderAt riemannXi z ≠ ⊤ := by
          rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
            (fun w => analyticOnNhd_riemannXi w (Set.mem_univ w))]
          intro h; have := congrFun h 0; rw [riemannXi_zero] at this; norm_num at this
        have hcast := Nat.cast_analyticOrderNatAt hnetop
        by_contra h0'; push Not at h0'
        have hz0 : analyticOrderNatAt riemannXi z = 0 := Nat.eq_zero_of_le_zero h0'
        rw [hz0, Nat.cast_zero] at hcast; exact hne0 hcast.symm
      have hsupp : z ∈ (MeromorphicOn.divisor riemannXi ⊤).support := by
        rw [Function.mem_support]; intro h0'; rw [h0'] at hord_pos; simp at hord_pos
      exact ⟨⟨⟨z, hsupp⟩, ⟨0, hord_pos⟩⟩, ⟨h0, h1⟩, rfl⟩
  rw [Set.ncard_eq_toFinset_card S_I hS_fin]
  change (I_T.card : ℝ) = riemannZeta.N T
  rw [riemannZeta.N_eq_tsum_riemannXi_order T]
  have hB_eq : {z : ℂ | riemannXi z = 0 ∧ z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) T} =
      (Z_T : Set ℂ) := by
    ext z; exact (hmem_Z z).symm
  have hts : (∑' ρ : {z : ℂ // riemannXi z = 0 ∧ z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) T},
        (((meromorphicOrderAt riemannXi (ρ : ℂ)).untopD 0 : ℤ) : ℝ)) =
      ∑' ρ : (Z_T : Set ℂ), (((meromorphicOrderAt riemannXi (ρ : ℂ)).untopD 0 : ℤ) : ℝ) :=
    (Set.equivOfEq hB_eq).tsum_eq
      (fun ρ => (((meromorphicOrderAt riemannXi (ρ : ℂ)).untopD 0 : ℤ) : ℝ))
  rw [hts]
  -- Convert `∑' ρ : (Z_T : Set ℂ)` into `∑ z ∈ Z_T`
  rw [tsum_fintype]
  have hsum_coe : (∑ ρ : (Z_T : Set ℂ),
      (((meromorphicOrderAt riemannXi (ρ : ℂ)).untopD 0 : ℤ) : ℝ)) =
      ∑ z ∈ Z_T, (((meromorphicOrderAt riemannXi z).untopD 0 : ℤ) : ℝ) := by
    exact Finset.sum_coe_sort Z_T (fun z => (((meromorphicOrderAt riemannXi z).untopD 0 : ℤ) : ℝ))
  rw [hsum_coe]
  -- Count `I_T.card` fiberwise over `Z_T`
  have hcard : (I_T.card : ℝ) = ∑ z ∈ Z_T, ((I_T.filter (fun i => riemannXiZeros i = z)).card : ℝ) := by
    have h1 : I_T.card = ∑ z ∈ Z_T, (I_T.filter (fun i => riemannXiZeros i = z)).card := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := riemannXiZeros) (t := Z_T)
          (fun i hi => Finset.mem_image_of_mem _ hi)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.card_eq_sum_ones]
    exact_mod_cast h1
  rw [hcard]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hcard_z : (I_T.filter (fun i => riemannXiZeros i = z)).card =
      (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
    rw [← ncard_setOf_riemannXiZeros_eq z]
    have hfin_z := finite_setOf_riemannXiZeros_eq z
    rw [Set.ncard_eq_toFinset_card _ hfin_z]
    congr 1; ext i
    simp only [Finset.mem_filter, hmem_I, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.2
    · intro heq
      refine ⟨?_, heq⟩
      rw [heq]; exact ((hmem_Z z).mp hz).2.2
  rw [hcard_z]
  have hdiv : MeromorphicOn.divisor riemannXi ⊤ z = (meromorphicOrderAt riemannXi z).untopD 0 := by
    rw [Set.top_eq_univ]
    exact MeromorphicOn.divisor_apply analyticOnNhd_riemannXi.meromorphicOn (Set.mem_univ z)
  have hnn : 0 ≤ MeromorphicOn.divisor riemannXi ⊤ z := by
    rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi]; positivity
  rw [← hdiv]
  exact_mod_cast Int.toNat_of_nonneg hnn

lemma riemannXi_mem_support_of_zero_w {z : ℂ} (hξ : riemannXi z = 0) :
    0 < (MeromorphicOn.divisor riemannXi ⊤ z).toNat ∧
    z ∈ (MeromorphicOn.divisor riemannXi ⊤).support := by
  have hord_pos : 0 < (MeromorphicOn.divisor riemannXi ⊤ z).toNat := by
    rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannXi]
    simp only [Int.toNat_natCast]
    have hne0 : analyticOrderAt riemannXi z ≠ 0 :=
      ((analyticOnNhd_riemannXi z (Set.mem_univ _)).analyticOrderAt_ne_zero).mpr hξ
    have hnetop : analyticOrderAt riemannXi z ≠ ⊤ := by
      rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
        (fun w => analyticOnNhd_riemannXi w (Set.mem_univ w))]
      intro h; have := congrFun h 0; rw [riemannXi_zero] at this; norm_num at this
    have hcast := Nat.cast_analyticOrderNatAt hnetop
    by_contra h0; push Not at h0
    have hz0 : analyticOrderNatAt riemannXi z = 0 := Nat.eq_zero_of_le_zero h0
    rw [hz0, Nat.cast_zero] at hcast; exact hne0 hcast.symm
  have hsupp : z ∈ (MeromorphicOn.divisor riemannXi ⊤).support := by
    rw [Function.mem_support]; intro h0; rw [h0] at hord_pos; simp at hord_pos
  exact ⟨hord_pos, hsupp⟩

lemma gvZeroTermM_conj_w {σ H x : ℝ} (hH : 0 < H) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρim : ρ.im ≠ 0) :
    gvZeroTermM σ H x (starRingEnd ℂ ρ) = starRingEnd ℂ (gvZeroTermM σ H x ρ) := by
  unfold gvZeroTermM
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  congr 1
  simp only [Complex.conj_im]
  rcases lt_or_gt_of_ne hρim with hneg | hpos
  · simp only [show 0 < -ρ.im by linarith, ↓reduceIte, show ¬ 0 < ρ.im by linarith]
    have h := gvKM_neg_conj (σ := σ) hH (show starRingEnd ℂ ρ ≠ 0 by rwa [map_ne_zero])
    simpa [Complex.conj_conj] using (congrArg (starRingEnd ℂ) h).symm
  · simp only [show ¬ 0 < -ρ.im by linarith, ↓reduceIte, hpos]
    exact gvKM_neg_conj hH hρ0

lemma gvZeroTermm_conj_w {σ H x : ℝ} (hH : 0 < H) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρim : ρ.im ≠ 0) :
    gvZeroTermm σ H x (starRingEnd ℂ ρ) = starRingEnd ℂ (gvZeroTermm σ H x ρ) := by
  unfold gvZeroTermm
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  congr 1
  simp only [Complex.conj_im]
  rcases lt_or_gt_of_ne hρim with hneg | hpos
  · simp only [show 0 < -ρ.im by linarith, ↓reduceIte, show ¬ 0 < ρ.im by linarith]
    have h := gvKm_neg_conj (σ := σ) hH (show starRingEnd ℂ ρ ≠ 0 by rwa [map_ne_zero])
    simpa [Complex.conj_conj] using (congrArg (starRingEnd ℂ) h).symm
  · simp only [show ¬ 0 < -ρ.im by linarith, ↓reduceIte, hpos]
    exact gvKm_neg_conj hH hρ0


#print axioms ncard_Ioo_eq_N

end
end Psi094.Tail
