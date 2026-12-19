/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Zeta.Zeros.Interval

@[expose] public section

namespace Zeta.Certificates

open Real Set

structure GramPoint extends NonemptyInterval ℝ where
  idx : ℕ
  fstCutoff : ℕ
  fstBernoulli : ℕ
  sndCutoff : ℕ
  sndBernoulli : ℕ

noncomputable abbrev GramPoint.fstVal (G : GramPoint) : ℝ :=
  riemannSiegelThetaApproximant G.fstBernoulli G.fstCutoff G.fst

noncomputable abbrev GramPoint.sndVal (G : GramPoint) : ℝ :=
  riemannSiegelThetaApproximant G.sndBernoulli G.sndCutoff G.snd

structure GramPoint.Certificate (G : GramPoint) where
  fst_nonneg : 0 ≤ G.fst
  snd_nonneg : 0 ≤ G.snd
  fstBernoulli_pos : 0 < G.fstBernoulli
  sndBernoulli_pos : 0 < G.sndBernoulli
  fst_bound : G.idx * π - G.fstVal >
    riemannSiegelThetaStirlingErrorBound' G.fstBernoulli G.fstCutoff G.fst
  snd_bound : G.sndVal - G.idx * π >
    riemannSiegelThetaStirlingErrorBound' G.sndBernoulli G.sndCutoff G.snd

structure GramBlock where
  left : GramPoint
  right : GramPoint
  zeros : List (NonemptyInterval ℝ)
  seq : left.idx + 1 = right.idx
  separated : left.snd ≤ right.fst

structure GramBlock.Certificate (G : GramBlock) where
  left_certificate : G.left.Certificate
  right_certificate : G.right.Certificate
  has_zero : ∀ z ∈ G.zeros, ∃ t ∈ Set.Ioo z.fst z.snd, riemannZeta (1 / 2 + Complex.I * t) = 0
  contains_zero : ∃ z ∈ G.zeros, z.fst ∈ Icc G.left.snd G.right.fst ∧
    z.snd ∈ Icc G.left.snd G.right.fst

structure CertifiedGramBlockSeq where
  blocks : List GramBlock
  seq : blocks.IsChain fun a b ↦ a.right.idx = b.left.idx
  cert : ∀ b ∈ blocks, b.Certificate
  non_empty : blocks ≠ []
  wide : (5 + (0.128 : ℝ) * ((blocks.getLast non_empty).right.snd / (2 * π)).log) <
    ((blocks.getLast non_empty).right.fst - (blocks.head non_empty).left.snd) / 2
  high : 168 * π < (blocks.head non_empty).left.fst

abbrev CertifiedGramBlockSeq.minIdx (C : CertifiedGramBlockSeq) : ℕ :=
  (C.blocks.head C.non_empty).left.idx

theorem GramPoint.certificate_theta_left_lt {G : GramPoint} (h : G.Certificate) :
    riemannSiegelTheta G.fst < (G.idx : ℝ) * π := by
  have hb := abs_le.1 <| abs_riemannSiegelTheta_sub_stirling_shift_le' (N := G.fstCutoff)
    h.fstBernoulli_pos h.fst_nonneg
  linarith [hb.2, h.fst_bound]

theorem GramPoint.certificate_theta_right_gt {G : GramPoint} (h : G.Certificate) :
    (G.idx : ℝ) * π < riemannSiegelTheta G.snd := by
  have hb := abs_le.1 <| abs_riemannSiegelTheta_sub_stirling_shift_le' (N := G.sndCutoff)
    h.sndBernoulli_pos h.snd_nonneg
  linarith [hb.1, h.snd_bound]

theorem CertifiedGramBlockSeq.getElem_left_idx (S : CertifiedGramBlockSeq) (j : ℕ) :
    ∀ (hj : j < S.blocks.length),
      (S.blocks[j]).left.idx = (S.blocks.head S.non_empty).left.idx + j := by
  induction j with
  | zero => intro hj; rw [List.head_eq_getElem_zero S.non_empty, Nat.add_zero]
  | succ i ih =>
    intro hj
    have hi : i < S.blocks.length := Nat.lt_of_succ_lt hj
    linarith [List.isChain_iff_getElem.1 S.seq i (by lia), (S.blocks[i]'hi).seq, ih hi]

end Zeta.Certificates
