import Psi094.Billion.Kernel
import Opt.MidRange1e8.SieveSound

/-!
# Coverage up to 2^30

The seed mask only needs to cover the odd integers through 32767.
Power records are generated per prime, then sorted. This keeps computation
of the complete prime-power list independent of the number of sieve chunks.
-/

namespace Psi094.Billion
open Buthe ArithmeticFunction
open Buthe.Opt.Stage3MidRangeKernel
open Buthe.Opt.MidRange1e8.SieveKernel
open Buthe.Opt.MidRange1e8.SieveSoundBase
open Buthe.Opt.MidRange1e8.SieveSound

set_option maxRecDepth 262144
set_option maxHeartbeats 600000

theorem smallMask_prime {n : ℕ} (hn3 : 3 ≤ n) (hnLe : n < 32768) (hnOdd : n % 2 = 1) :
    smallMask.testBit (n / 2) = false ↔ n.Prime := by
  have hj : n / 2 < 16384 := by omega
  have h2j : 2 * (n / 2) + 1 = n := by omega
  have htb := buildAllOddMaskAux_testBit hj 90 3 0 (by omega) (by omega)
  rw [h2j, Nat.zero_testBit] at htb
  rw [smallMask, Bool.eq_false_iff, ne_eq, htb, odd_prime_iff_no_odd_dvd hn3 hnOdd]
  simp only [Bool.false_eq_true, false_or, not_exists, not_and]
  constructor
  · intro h d hd3 hdOdd hd2 hdvd
    have hd181 : d ≤ 181 := by nlinarith
    have hk : (d - 3) / 2 < 90 := by omega
    have hdeq : 3 + 2 * ((d - 3) / 2) = d := by omega
    exact h ((d - 3) / 2) hk (hdeq.symm ▸ hd2) (hdeq.symm ▸ hdvd)
  · intro h k hk h1 h2
    exact h (3 + 2 * k) (by omega) (by omega) h1 h2

theorem smallOps_good : OddPrimesGood stop smallOps := by
  constructor
  · intro p hp
    simp only [smallOps, List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.ble_eq,
      Nat.beq_eq, Bool.not_eq_true'] at hp
    exact ⟨hp.2.1.1, hp.2.1.2, (smallMask_prime hp.2.1.1 hp.1 hp.2.1.2).mp hp.2.2⟩
  · intro p h3 hodd hp hsq
    have hlt : p < 32768 := by
      have hle : p ≤ 32768 := by unfold stop at hsq; nlinarith
      omega
    simp only [smallOps, List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.ble_eq,
      Nat.beq_eq, Bool.not_eq_true']
    exact ⟨hlt, ⟨⟨h3, hodd⟩, (smallMask_prime h3 hlt hodd).mpr hp⟩⟩

theorem logAt_sound {p : ℕ} (hp : p.Prime) :
    ((logAt p).lo : ℝ) / Q40R ≤ Real.log (p : ℝ) ∧
    Real.log (p : ℝ) ≤ ((logAt p).hi : ℝ) / Q40R := by
  let k := p.log2
  have h2 := nextLog40_sound (n := 2) (prevLo := 0) (prevHi := 0)
    (by decide) (by intro h; omega)
  let l2 := nextLog40 2 0 0
  have hbot : ((k * l2.lo : ℕ) : ℝ) / Q40R ≤ Real.log ((2^k : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2.1 (by positivity)
  have htop : Real.log ((2^k : ℕ) : ℝ) ≤ ((k * l2.hi : ℕ) : ℝ) / Q40R := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2.2 (by positivity)
  have h := logStep40_sound (W := p - 2^k) (by positivity : 0 < 2^k) hbot htop
  rw [Nat.add_sub_of_le (show 2^k ≤ p from Nat.log2_self_le hp.ne_zero)] at h
  exact h

private lemma mem_exps {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (h : p^k ≤ stop) :
    k ∈ exps p := by
  have hkle : k < 31 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    exact lt_of_le_of_lt ((Nat.pow_le_pow_left hp.two_le k).trans h) (by decide)
  unfold exps
  split
  · rename_i h25
    have h25' := Nat.ble_eq.mp h25
    have hk2 : k = 2 := by
      by_contra hne
      have hl : 1025^3 ≤ p^k :=
        (Nat.pow_le_pow_left h25' 3).trans (Nat.pow_le_pow_right hp.pos (by omega))
      exact absurd (hl.trans h) (by decide)
    simp [hk2]
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr hkle, Nat.ble_eq.mpr hk⟩

private lemma exp_ge {p k : ℕ} (h : k ∈ exps p) : 2 ≤ k := by
  unfold exps at h
  split at h
  · simp at h; omega
  · exact Nat.ble_eq.mp (List.mem_filter.mp h).2

private theorem strictlyAfter_sound {v : ℕ} {pp : List PPEntry}
    (h : strictlyAfter v pp = true) :
    (∀ e ∈ pp, v < e.pk) ∧ pp.Pairwise (fun a b => a.pk < b.pk) := by
  induction pp generalizing v with
  | nil => simp
  | cons a l ih =>
    rw [strictlyAfter, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hl, hs⟩ := ih h.2
    refine ⟨fun e he => ?_, List.pairwise_cons.mpr ⟨hl, hs⟩⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact lt_trans h.1 (hl e he)

lemma mem_mergePP (e : PPEntry) (n : ℕ) (xs ys : List PPEntry) :
    e ∈ mergePP n xs ys ↔ e ∈ xs ∨ e ∈ ys := by
  induction n generalizing xs ys with
  | zero => simp [mergePP]
  | succ n ih =>
    cases xs with
    | nil => simp [mergePP]
    | cons x xs =>
      cases ys with
      | nil => simp [mergePP]
      | cons y ys =>
        rw [mergePP]
        split <;> simp only [List.mem_cons, ih] <;> tauto

lemma mem_orderPP (e : PPEntry) (n : ℕ) (xs : List PPEntry) :
    e ∈ orderPP n xs ↔ e ∈ xs := by
  induction n generalizing xs with
  | zero => simp [orderPP]
  | succ n ih =>
    match xs with
    | [] => simp [orderPP]
    | [_] => simp [orderPP]
    | a :: b :: l =>
      rw [orderPP]
      rw [mem_mergePP, ih, ih, ← List.mem_append, List.take_append_drop]

theorem checkBook_sound {ps : List ℕ} {pp : List PPEntry}
    (h : checkBook ps pp = true) :
    OddPrimesGood stop ps ∧ PPValidRange start stop pp := by
  simp only [checkBook, Bool.and_eq_true] at h
  have hp : OddPrimesGood stop ps := (natListBeq_eq h.1.1 : smallOps = ps) ▸ smallOps_good
  have heq : allPowers ps = pp := ppListBeq_eq h.1.2
  refine ⟨hp, (strictlyAfter_sound h.2).2, ?_, ?_⟩
  · intro e he
    rw [← heq, allPowers, mem_orderPP, List.mem_flatMap] at he
    obtain ⟨p,hp',he⟩ := he
    have hpr : p.Prime := by
      rcases List.mem_cons.mp hp' with rfl | hps
      · exact Nat.prime_two
      · exact (hp.1 p hps).2.2
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hh := List.mem_filter.mp hk
    have hk2 := exp_ge hh.1
    have hb := hh.2
    simp only [Bool.and_eq_true] at hb
    refine ⟨Nat.blt_eq.mp hb.1, Nat.ble_eq.mp hb.2, ⟨p,k,hpr,hk2,rfl⟩, ?_⟩
    dsimp only
    rw [vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime hpr]
    exact logAt_sound hpr
  · rintro m hl hu ⟨p,k,hpr,hk,rfl⟩
    have hps : p ∈ 2 :: ps := by
      rcases hpr.eq_two_or_odd with rfl | ho
      · exact List.mem_cons_self
      · have hodd : p % 2 = 1 := by omega
        have h3 : 3 ≤ p := by have := hpr.two_le; omega
        have hsq : p * p ≤ stop := by
          rw [← pow_two]
          exact (Nat.pow_le_pow_right hpr.pos hk).trans hu
        exact List.mem_cons_of_mem _ (hp.2 p h3 hodd hpr hsq)
    refine ⟨⟨p^k, (logAt p).lo, (logAt p).hi⟩, ?_, rfl⟩
    rw [← heq, allPowers, mem_orderPP, List.mem_flatMap]
    exact ⟨p, hps, List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨mem_exps hpr hk hu,
      by simpa only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] using And.intro hl hu⟩, rfl⟩⟩

theorem trim_good {n : ℕ} {ps : List ℕ} (hn : n ≤ stop) (hp : OddPrimesGood stop ps) :
    OddPrimesGood n (trim n ps) := by
  refine ⟨fun d hd => hp.1 d (List.mem_filter.mp hd).1, fun p h3 ho hpr hsq => ?_⟩
  exact List.mem_filter.mpr ⟨hp.2 p h3 ho hpr (hsq.trans hn), Nat.ble_eq.mpr hsq⟩

#print axioms checkBook_sound

end Psi094.Billion
