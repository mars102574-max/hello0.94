import Opt.MidRange1e8.SieveSound
import Opt.Stage3MidRangeEndToEnd
import Opt.MidRange1e8.SieveChunk00
import Opt.MidRange1e8.SieveChunk01
import Opt.MidRange1e8.SieveChunk02
import Opt.MidRange1e8.SieveChunk03
import Opt.MidRange1e8.SieveChunk04
import Opt.MidRange1e8.SieveChunk05
import Opt.MidRange1e8.SieveChunk06
import Opt.MidRange1e8.SieveChunk07
import Opt.MidRange1e8.SieveChunk08
import Opt.MidRange1e8.SieveChunk09
import Opt.MidRange1e8.SieveChunk10
import Opt.MidRange1e8.SieveChunk11
import Opt.MidRange1e8.SieveChunk12
import Opt.MidRange1e8.SieveChunk13
import Opt.MidRange1e8.SieveChunk14
import Opt.MidRange1e8.SieveChunk15
import Opt.MidRange1e8.SieveChunk16
import Opt.MidRange1e8.SieveChunk17
import Opt.MidRange1e8.SieveChunk18
import Opt.MidRange1e8.SieveChunk19
import Opt.MidRange1e8.SieveChunk20
import Opt.MidRange1e8.SieveChunk21
import Opt.MidRange1e8.SieveChunk22
import Opt.MidRange1e8.SieveChunk23

/-!
# Unconditional Closed `Buthe.PsiBoundOn 11 100000000` (`> 10^8`, Zero RH!)

Chains all 24 pure-`Init` Q40 bitmask sieve chunks (`SieveChunk00..23`, covering `(2,097,152, 100,663,296]`)
onto `Stage3MidRangeEndToEnd.psiBoundOn_11_2097152` to prove `|ψ(x) - x| ≤ 47/50 * √x` unconditionally
for ALL real `x ∈ (11, 100,663,296]` (and clean milestones `16,777,216`, `33,554,432`, `67,108,864`, `100,000,000`).
-/

namespace Buthe.Opt.MidRange1e8.SieveEndToEnd
open Buthe Buthe.Opt.FullRHAnalytic Buthe.Opt.Stage3MidRangeEndToEnd
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit Buthe.Opt.MidRange1e8.SieveSound

private theorem hInitAll :
    ChunkStateGood INIT_LIM_1E8 initPsiLo initPsiHi initLgLo initLgHi ∧
    OddPrimesGood MAX_N_1E8 allOddPrimes ∧
    PPValidRange INIT_LIM_1E8 MAX_N_1E8 ppTail_00 :=
  checkInit1e8_sound (by unfold INIT_LIM_1E8 MAX_N_1E8; omega) (by unfold INIT_LIM_1E8 MAX_N_1E8; norm_num) init_ok

private theorem hPPTail_00 : PPValidRange 16384 MAX_N_1E8 ppTail_00 := hInitAll.2.2
private theorem hPPSplit_00 : PPValidRange 16384 4194304 pp_00 ∧ PPValidRange 4194304 MAX_N_1E8 ppTail_01 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_00 pp_00_bounds_ok ppTail_01_bounds_ok
private theorem hPP_00 : PPValidRange 16384 4194304 pp_00 := hPPSplit_00.1
private theorem hPPTail_01 : PPValidRange 4194304 MAX_N_1E8 ppTail_01 := hPPSplit_00.2
private theorem hPPSplit_01 : PPValidRange 4194304 8388608 pp_01 ∧ PPValidRange 8388608 MAX_N_1E8 ppTail_02 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_01 pp_01_bounds_ok ppTail_02_bounds_ok
private theorem hPP_01 : PPValidRange 4194304 8388608 pp_01 := hPPSplit_01.1
private theorem hPPTail_02 : PPValidRange 8388608 MAX_N_1E8 ppTail_02 := hPPSplit_01.2
private theorem hPPSplit_02 : PPValidRange 8388608 12582912 pp_02 ∧ PPValidRange 12582912 MAX_N_1E8 ppTail_03 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_02 pp_02_bounds_ok ppTail_03_bounds_ok
private theorem hPP_02 : PPValidRange 8388608 12582912 pp_02 := hPPSplit_02.1
private theorem hPPTail_03 : PPValidRange 12582912 MAX_N_1E8 ppTail_03 := hPPSplit_02.2
private theorem hPPSplit_03 : PPValidRange 12582912 16777216 pp_03 ∧ PPValidRange 16777216 MAX_N_1E8 ppTail_04 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_03 pp_03_bounds_ok ppTail_04_bounds_ok
private theorem hPP_03 : PPValidRange 12582912 16777216 pp_03 := hPPSplit_03.1
private theorem hPPTail_04 : PPValidRange 16777216 MAX_N_1E8 ppTail_04 := hPPSplit_03.2
private theorem hPPSplit_04 : PPValidRange 16777216 20971520 pp_04 ∧ PPValidRange 20971520 MAX_N_1E8 ppTail_05 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_04 pp_04_bounds_ok ppTail_05_bounds_ok
private theorem hPP_04 : PPValidRange 16777216 20971520 pp_04 := hPPSplit_04.1
private theorem hPPTail_05 : PPValidRange 20971520 MAX_N_1E8 ppTail_05 := hPPSplit_04.2
private theorem hPPSplit_05 : PPValidRange 20971520 25165824 pp_05 ∧ PPValidRange 25165824 MAX_N_1E8 ppTail_06 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_05 pp_05_bounds_ok ppTail_06_bounds_ok
private theorem hPP_05 : PPValidRange 20971520 25165824 pp_05 := hPPSplit_05.1
private theorem hPPTail_06 : PPValidRange 25165824 MAX_N_1E8 ppTail_06 := hPPSplit_05.2
private theorem hPPSplit_06 : PPValidRange 25165824 29360128 pp_06 ∧ PPValidRange 29360128 MAX_N_1E8 ppTail_07 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_06 pp_06_bounds_ok ppTail_07_bounds_ok
private theorem hPP_06 : PPValidRange 25165824 29360128 pp_06 := hPPSplit_06.1
private theorem hPPTail_07 : PPValidRange 29360128 MAX_N_1E8 ppTail_07 := hPPSplit_06.2
private theorem hPPSplit_07 : PPValidRange 29360128 33554432 pp_07 ∧ PPValidRange 33554432 MAX_N_1E8 ppTail_08 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_07 pp_07_bounds_ok ppTail_08_bounds_ok
private theorem hPP_07 : PPValidRange 29360128 33554432 pp_07 := hPPSplit_07.1
private theorem hPPTail_08 : PPValidRange 33554432 MAX_N_1E8 ppTail_08 := hPPSplit_07.2
private theorem hPPSplit_08 : PPValidRange 33554432 37748736 pp_08 ∧ PPValidRange 37748736 MAX_N_1E8 ppTail_09 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_08 pp_08_bounds_ok ppTail_09_bounds_ok
private theorem hPP_08 : PPValidRange 33554432 37748736 pp_08 := hPPSplit_08.1
private theorem hPPTail_09 : PPValidRange 37748736 MAX_N_1E8 ppTail_09 := hPPSplit_08.2
private theorem hPPSplit_09 : PPValidRange 37748736 41943040 pp_09 ∧ PPValidRange 41943040 MAX_N_1E8 ppTail_10 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_09 pp_09_bounds_ok ppTail_10_bounds_ok
private theorem hPP_09 : PPValidRange 37748736 41943040 pp_09 := hPPSplit_09.1
private theorem hPPTail_10 : PPValidRange 41943040 MAX_N_1E8 ppTail_10 := hPPSplit_09.2
private theorem hPPSplit_10 : PPValidRange 41943040 46137344 pp_10 ∧ PPValidRange 46137344 MAX_N_1E8 ppTail_11 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_10 pp_10_bounds_ok ppTail_11_bounds_ok
private theorem hPP_10 : PPValidRange 41943040 46137344 pp_10 := hPPSplit_10.1
private theorem hPPTail_11 : PPValidRange 46137344 MAX_N_1E8 ppTail_11 := hPPSplit_10.2
private theorem hPPSplit_11 : PPValidRange 46137344 50331648 pp_11 ∧ PPValidRange 50331648 MAX_N_1E8 ppTail_12 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_11 pp_11_bounds_ok ppTail_12_bounds_ok
private theorem hPP_11 : PPValidRange 46137344 50331648 pp_11 := hPPSplit_11.1
private theorem hPPTail_12 : PPValidRange 50331648 MAX_N_1E8 ppTail_12 := hPPSplit_11.2
private theorem hPPSplit_12 : PPValidRange 50331648 54525952 pp_12 ∧ PPValidRange 54525952 MAX_N_1E8 ppTail_13 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_12 pp_12_bounds_ok ppTail_13_bounds_ok
private theorem hPP_12 : PPValidRange 50331648 54525952 pp_12 := hPPSplit_12.1
private theorem hPPTail_13 : PPValidRange 54525952 MAX_N_1E8 ppTail_13 := hPPSplit_12.2
private theorem hPPSplit_13 : PPValidRange 54525952 58720256 pp_13 ∧ PPValidRange 58720256 MAX_N_1E8 ppTail_14 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_13 pp_13_bounds_ok ppTail_14_bounds_ok
private theorem hPP_13 : PPValidRange 54525952 58720256 pp_13 := hPPSplit_13.1
private theorem hPPTail_14 : PPValidRange 58720256 MAX_N_1E8 ppTail_14 := hPPSplit_13.2
private theorem hPPSplit_14 : PPValidRange 58720256 62914560 pp_14 ∧ PPValidRange 62914560 MAX_N_1E8 ppTail_15 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_14 pp_14_bounds_ok ppTail_15_bounds_ok
private theorem hPP_14 : PPValidRange 58720256 62914560 pp_14 := hPPSplit_14.1
private theorem hPPTail_15 : PPValidRange 62914560 MAX_N_1E8 ppTail_15 := hPPSplit_14.2
private theorem hPPSplit_15 : PPValidRange 62914560 67108864 pp_15 ∧ PPValidRange 67108864 MAX_N_1E8 ppTail_16 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_15 pp_15_bounds_ok ppTail_16_bounds_ok
private theorem hPP_15 : PPValidRange 62914560 67108864 pp_15 := hPPSplit_15.1
private theorem hPPTail_16 : PPValidRange 67108864 MAX_N_1E8 ppTail_16 := hPPSplit_15.2
private theorem hPPSplit_16 : PPValidRange 67108864 71303168 pp_16 ∧ PPValidRange 71303168 MAX_N_1E8 ppTail_17 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_16 pp_16_bounds_ok ppTail_17_bounds_ok
private theorem hPP_16 : PPValidRange 67108864 71303168 pp_16 := hPPSplit_16.1
private theorem hPPTail_17 : PPValidRange 71303168 MAX_N_1E8 ppTail_17 := hPPSplit_16.2
private theorem hPPSplit_17 : PPValidRange 71303168 75497472 pp_17 ∧ PPValidRange 75497472 MAX_N_1E8 ppTail_18 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_17 pp_17_bounds_ok ppTail_18_bounds_ok
private theorem hPP_17 : PPValidRange 71303168 75497472 pp_17 := hPPSplit_17.1
private theorem hPPTail_18 : PPValidRange 75497472 MAX_N_1E8 ppTail_18 := hPPSplit_17.2
private theorem hPPSplit_18 : PPValidRange 75497472 79691776 pp_18 ∧ PPValidRange 79691776 MAX_N_1E8 ppTail_19 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_18 pp_18_bounds_ok ppTail_19_bounds_ok
private theorem hPP_18 : PPValidRange 75497472 79691776 pp_18 := hPPSplit_18.1
private theorem hPPTail_19 : PPValidRange 79691776 MAX_N_1E8 ppTail_19 := hPPSplit_18.2
private theorem hPPSplit_19 : PPValidRange 79691776 83886080 pp_19 ∧ PPValidRange 83886080 MAX_N_1E8 ppTail_20 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_19 pp_19_bounds_ok ppTail_20_bounds_ok
private theorem hPP_19 : PPValidRange 79691776 83886080 pp_19 := hPPSplit_19.1
private theorem hPPTail_20 : PPValidRange 83886080 MAX_N_1E8 ppTail_20 := hPPSplit_19.2
private theorem hPPSplit_20 : PPValidRange 83886080 88080384 pp_20 ∧ PPValidRange 88080384 MAX_N_1E8 ppTail_21 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_20 pp_20_bounds_ok ppTail_21_bounds_ok
private theorem hPP_20 : PPValidRange 83886080 88080384 pp_20 := hPPSplit_20.1
private theorem hPPTail_21 : PPValidRange 88080384 MAX_N_1E8 ppTail_21 := hPPSplit_20.2
private theorem hPPSplit_21 : PPValidRange 88080384 92274688 pp_21 ∧ PPValidRange 92274688 MAX_N_1E8 ppTail_22 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_21 pp_21_bounds_ok ppTail_22_bounds_ok
private theorem hPP_21 : PPValidRange 88080384 92274688 pp_21 := hPPSplit_21.1
private theorem hPPTail_22 : PPValidRange 92274688 MAX_N_1E8 ppTail_22 := hPPSplit_21.2
private theorem hPPSplit_22 : PPValidRange 92274688 96468992 pp_22 ∧ PPValidRange 96468992 MAX_N_1E8 ppTail_23 :=
  ppValidRange_split (by omega) (by unfold MAX_N_1E8; omega) hPPTail_22 pp_22_bounds_ok ppTail_23_bounds_ok
private theorem hPP_22 : PPValidRange 92274688 96468992 pp_22 := hPPSplit_22.1
private theorem hPPTail_23 : PPValidRange 96468992 MAX_N_1E8 ppTail_23 := hPPSplit_22.2
private theorem hPP_23 : PPValidRange 96468992 100663296 pp_23 := hPPTail_23

private theorem hChunk_00 :
    ChunkStateGood 4194304 SieveChunk00.psiLoOut SieveChunk00.psiHiOut SieveChunk00.lgLoOut SieveChunk00.lgHiOut ∧
    Buthe.PsiBoundOn 2097152 4194304 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (0 * SEG_W_1E8)) SieveChunk00.psiLoIn SieveChunk00.psiHiIn SieveChunk00.lgLoIn SieveChunk00.lgHiIn := by
    rw [show max INIT_LIM_1E8 (0 * SEG_W_1E8) = 16384 by decide]
    exact hInitAll.1
  have hOps : OddPrimesGood ((0 + 16) * SEG_W_1E8) ops_00 := by
    rw [show (0 + 16) * SEG_W_1E8 = 4194304 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_00_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (0 * SEG_W_1E8)) ((0 + 16) * SEG_W_1E8) pp_00 := by
    rw [show max INIT_LIM_1E8 (0 * SEG_W_1E8) = 16384 by decide, show (0 + 16) * SEG_W_1E8 = 4194304 by decide]
    exact hPP_00
  have h := checkSieveChunk1e8_sound (startSeg := 0) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk00.chunk_ok
  rw [show (0 + 16) * SEG_W_1E8 = 4194304 by decide, show max CHECK_FROM_1E8 (0 * SEG_W_1E8) = 2097152 by decide, show max CHECK_FROM_1E8 4194304 = 4194304 by decide] at h
  exact h

private theorem hChunk_01 :
    ChunkStateGood 8388608 SieveChunk01.psiLoOut SieveChunk01.psiHiOut SieveChunk01.lgLoOut SieveChunk01.lgHiOut ∧
    Buthe.PsiBoundOn 4194304 8388608 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (16 * SEG_W_1E8)) SieveChunk01.psiLoIn SieveChunk01.psiHiIn SieveChunk01.lgLoIn SieveChunk01.lgHiIn := by
    rw [show max INIT_LIM_1E8 (16 * SEG_W_1E8) = 4194304 by decide]
    exact hChunk_00.1
  have hOps : OddPrimesGood ((16 + 16) * SEG_W_1E8) ops_01 := by
    rw [show (16 + 16) * SEG_W_1E8 = 8388608 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_01_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (16 * SEG_W_1E8)) ((16 + 16) * SEG_W_1E8) pp_01 := by
    rw [show max INIT_LIM_1E8 (16 * SEG_W_1E8) = 4194304 by decide, show (16 + 16) * SEG_W_1E8 = 8388608 by decide]
    exact hPP_01
  have h := checkSieveChunk1e8_sound (startSeg := 16) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk01.chunk_ok
  rw [show (16 + 16) * SEG_W_1E8 = 8388608 by decide, show max CHECK_FROM_1E8 (16 * SEG_W_1E8) = 4194304 by decide, show max CHECK_FROM_1E8 8388608 = 8388608 by decide] at h
  exact h

private theorem hChunk_02 :
    ChunkStateGood 12582912 SieveChunk02.psiLoOut SieveChunk02.psiHiOut SieveChunk02.lgLoOut SieveChunk02.lgHiOut ∧
    Buthe.PsiBoundOn 8388608 12582912 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (32 * SEG_W_1E8)) SieveChunk02.psiLoIn SieveChunk02.psiHiIn SieveChunk02.lgLoIn SieveChunk02.lgHiIn := by
    rw [show max INIT_LIM_1E8 (32 * SEG_W_1E8) = 8388608 by decide]
    exact hChunk_01.1
  have hOps : OddPrimesGood ((32 + 16) * SEG_W_1E8) ops_02 := by
    rw [show (32 + 16) * SEG_W_1E8 = 12582912 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_02_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (32 * SEG_W_1E8)) ((32 + 16) * SEG_W_1E8) pp_02 := by
    rw [show max INIT_LIM_1E8 (32 * SEG_W_1E8) = 8388608 by decide, show (32 + 16) * SEG_W_1E8 = 12582912 by decide]
    exact hPP_02
  have h := checkSieveChunk1e8_sound (startSeg := 32) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk02.chunk_ok
  rw [show (32 + 16) * SEG_W_1E8 = 12582912 by decide, show max CHECK_FROM_1E8 (32 * SEG_W_1E8) = 8388608 by decide, show max CHECK_FROM_1E8 12582912 = 12582912 by decide] at h
  exact h

private theorem hChunk_03 :
    ChunkStateGood 16777216 SieveChunk03.psiLoOut SieveChunk03.psiHiOut SieveChunk03.lgLoOut SieveChunk03.lgHiOut ∧
    Buthe.PsiBoundOn 12582912 16777216 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (48 * SEG_W_1E8)) SieveChunk03.psiLoIn SieveChunk03.psiHiIn SieveChunk03.lgLoIn SieveChunk03.lgHiIn := by
    rw [show max INIT_LIM_1E8 (48 * SEG_W_1E8) = 12582912 by decide]
    exact hChunk_02.1
  have hOps : OddPrimesGood ((48 + 16) * SEG_W_1E8) ops_03 := by
    rw [show (48 + 16) * SEG_W_1E8 = 16777216 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_03_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (48 * SEG_W_1E8)) ((48 + 16) * SEG_W_1E8) pp_03 := by
    rw [show max INIT_LIM_1E8 (48 * SEG_W_1E8) = 12582912 by decide, show (48 + 16) * SEG_W_1E8 = 16777216 by decide]
    exact hPP_03
  have h := checkSieveChunk1e8_sound (startSeg := 48) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk03.chunk_ok
  rw [show (48 + 16) * SEG_W_1E8 = 16777216 by decide, show max CHECK_FROM_1E8 (48 * SEG_W_1E8) = 12582912 by decide, show max CHECK_FROM_1E8 16777216 = 16777216 by decide] at h
  exact h

private theorem hChunk_04 :
    ChunkStateGood 20971520 SieveChunk04.psiLoOut SieveChunk04.psiHiOut SieveChunk04.lgLoOut SieveChunk04.lgHiOut ∧
    Buthe.PsiBoundOn 16777216 20971520 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (64 * SEG_W_1E8)) SieveChunk04.psiLoIn SieveChunk04.psiHiIn SieveChunk04.lgLoIn SieveChunk04.lgHiIn := by
    rw [show max INIT_LIM_1E8 (64 * SEG_W_1E8) = 16777216 by decide]
    exact hChunk_03.1
  have hOps : OddPrimesGood ((64 + 16) * SEG_W_1E8) ops_04 := by
    rw [show (64 + 16) * SEG_W_1E8 = 20971520 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_04_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (64 * SEG_W_1E8)) ((64 + 16) * SEG_W_1E8) pp_04 := by
    rw [show max INIT_LIM_1E8 (64 * SEG_W_1E8) = 16777216 by decide, show (64 + 16) * SEG_W_1E8 = 20971520 by decide]
    exact hPP_04
  have h := checkSieveChunk1e8_sound (startSeg := 64) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk04.chunk_ok
  rw [show (64 + 16) * SEG_W_1E8 = 20971520 by decide, show max CHECK_FROM_1E8 (64 * SEG_W_1E8) = 16777216 by decide, show max CHECK_FROM_1E8 20971520 = 20971520 by decide] at h
  exact h

private theorem hChunk_05 :
    ChunkStateGood 25165824 SieveChunk05.psiLoOut SieveChunk05.psiHiOut SieveChunk05.lgLoOut SieveChunk05.lgHiOut ∧
    Buthe.PsiBoundOn 20971520 25165824 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (80 * SEG_W_1E8)) SieveChunk05.psiLoIn SieveChunk05.psiHiIn SieveChunk05.lgLoIn SieveChunk05.lgHiIn := by
    rw [show max INIT_LIM_1E8 (80 * SEG_W_1E8) = 20971520 by decide]
    exact hChunk_04.1
  have hOps : OddPrimesGood ((80 + 16) * SEG_W_1E8) ops_05 := by
    rw [show (80 + 16) * SEG_W_1E8 = 25165824 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_05_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (80 * SEG_W_1E8)) ((80 + 16) * SEG_W_1E8) pp_05 := by
    rw [show max INIT_LIM_1E8 (80 * SEG_W_1E8) = 20971520 by decide, show (80 + 16) * SEG_W_1E8 = 25165824 by decide]
    exact hPP_05
  have h := checkSieveChunk1e8_sound (startSeg := 80) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk05.chunk_ok
  rw [show (80 + 16) * SEG_W_1E8 = 25165824 by decide, show max CHECK_FROM_1E8 (80 * SEG_W_1E8) = 20971520 by decide, show max CHECK_FROM_1E8 25165824 = 25165824 by decide] at h
  exact h

private theorem hChunk_06 :
    ChunkStateGood 29360128 SieveChunk06.psiLoOut SieveChunk06.psiHiOut SieveChunk06.lgLoOut SieveChunk06.lgHiOut ∧
    Buthe.PsiBoundOn 25165824 29360128 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (96 * SEG_W_1E8)) SieveChunk06.psiLoIn SieveChunk06.psiHiIn SieveChunk06.lgLoIn SieveChunk06.lgHiIn := by
    rw [show max INIT_LIM_1E8 (96 * SEG_W_1E8) = 25165824 by decide]
    exact hChunk_05.1
  have hOps : OddPrimesGood ((96 + 16) * SEG_W_1E8) ops_06 := by
    rw [show (96 + 16) * SEG_W_1E8 = 29360128 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_06_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (96 * SEG_W_1E8)) ((96 + 16) * SEG_W_1E8) pp_06 := by
    rw [show max INIT_LIM_1E8 (96 * SEG_W_1E8) = 25165824 by decide, show (96 + 16) * SEG_W_1E8 = 29360128 by decide]
    exact hPP_06
  have h := checkSieveChunk1e8_sound (startSeg := 96) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk06.chunk_ok
  rw [show (96 + 16) * SEG_W_1E8 = 29360128 by decide, show max CHECK_FROM_1E8 (96 * SEG_W_1E8) = 25165824 by decide, show max CHECK_FROM_1E8 29360128 = 29360128 by decide] at h
  exact h

private theorem hChunk_07 :
    ChunkStateGood 33554432 SieveChunk07.psiLoOut SieveChunk07.psiHiOut SieveChunk07.lgLoOut SieveChunk07.lgHiOut ∧
    Buthe.PsiBoundOn 29360128 33554432 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (112 * SEG_W_1E8)) SieveChunk07.psiLoIn SieveChunk07.psiHiIn SieveChunk07.lgLoIn SieveChunk07.lgHiIn := by
    rw [show max INIT_LIM_1E8 (112 * SEG_W_1E8) = 29360128 by decide]
    exact hChunk_06.1
  have hOps : OddPrimesGood ((112 + 16) * SEG_W_1E8) ops_07 := by
    rw [show (112 + 16) * SEG_W_1E8 = 33554432 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_07_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (112 * SEG_W_1E8)) ((112 + 16) * SEG_W_1E8) pp_07 := by
    rw [show max INIT_LIM_1E8 (112 * SEG_W_1E8) = 29360128 by decide, show (112 + 16) * SEG_W_1E8 = 33554432 by decide]
    exact hPP_07
  have h := checkSieveChunk1e8_sound (startSeg := 112) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk07.chunk_ok
  rw [show (112 + 16) * SEG_W_1E8 = 33554432 by decide, show max CHECK_FROM_1E8 (112 * SEG_W_1E8) = 29360128 by decide, show max CHECK_FROM_1E8 33554432 = 33554432 by decide] at h
  exact h

private theorem hChunk_08 :
    ChunkStateGood 37748736 SieveChunk08.psiLoOut SieveChunk08.psiHiOut SieveChunk08.lgLoOut SieveChunk08.lgHiOut ∧
    Buthe.PsiBoundOn 33554432 37748736 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (128 * SEG_W_1E8)) SieveChunk08.psiLoIn SieveChunk08.psiHiIn SieveChunk08.lgLoIn SieveChunk08.lgHiIn := by
    rw [show max INIT_LIM_1E8 (128 * SEG_W_1E8) = 33554432 by decide]
    exact hChunk_07.1
  have hOps : OddPrimesGood ((128 + 16) * SEG_W_1E8) ops_08 := by
    rw [show (128 + 16) * SEG_W_1E8 = 37748736 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_08_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (128 * SEG_W_1E8)) ((128 + 16) * SEG_W_1E8) pp_08 := by
    rw [show max INIT_LIM_1E8 (128 * SEG_W_1E8) = 33554432 by decide, show (128 + 16) * SEG_W_1E8 = 37748736 by decide]
    exact hPP_08
  have h := checkSieveChunk1e8_sound (startSeg := 128) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk08.chunk_ok
  rw [show (128 + 16) * SEG_W_1E8 = 37748736 by decide, show max CHECK_FROM_1E8 (128 * SEG_W_1E8) = 33554432 by decide, show max CHECK_FROM_1E8 37748736 = 37748736 by decide] at h
  exact h

private theorem hChunk_09 :
    ChunkStateGood 41943040 SieveChunk09.psiLoOut SieveChunk09.psiHiOut SieveChunk09.lgLoOut SieveChunk09.lgHiOut ∧
    Buthe.PsiBoundOn 37748736 41943040 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (144 * SEG_W_1E8)) SieveChunk09.psiLoIn SieveChunk09.psiHiIn SieveChunk09.lgLoIn SieveChunk09.lgHiIn := by
    rw [show max INIT_LIM_1E8 (144 * SEG_W_1E8) = 37748736 by decide]
    exact hChunk_08.1
  have hOps : OddPrimesGood ((144 + 16) * SEG_W_1E8) ops_09 := by
    rw [show (144 + 16) * SEG_W_1E8 = 41943040 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_09_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (144 * SEG_W_1E8)) ((144 + 16) * SEG_W_1E8) pp_09 := by
    rw [show max INIT_LIM_1E8 (144 * SEG_W_1E8) = 37748736 by decide, show (144 + 16) * SEG_W_1E8 = 41943040 by decide]
    exact hPP_09
  have h := checkSieveChunk1e8_sound (startSeg := 144) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk09.chunk_ok
  rw [show (144 + 16) * SEG_W_1E8 = 41943040 by decide, show max CHECK_FROM_1E8 (144 * SEG_W_1E8) = 37748736 by decide, show max CHECK_FROM_1E8 41943040 = 41943040 by decide] at h
  exact h

private theorem hChunk_10 :
    ChunkStateGood 46137344 SieveChunk10.psiLoOut SieveChunk10.psiHiOut SieveChunk10.lgLoOut SieveChunk10.lgHiOut ∧
    Buthe.PsiBoundOn 41943040 46137344 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (160 * SEG_W_1E8)) SieveChunk10.psiLoIn SieveChunk10.psiHiIn SieveChunk10.lgLoIn SieveChunk10.lgHiIn := by
    rw [show max INIT_LIM_1E8 (160 * SEG_W_1E8) = 41943040 by decide]
    exact hChunk_09.1
  have hOps : OddPrimesGood ((160 + 16) * SEG_W_1E8) ops_10 := by
    rw [show (160 + 16) * SEG_W_1E8 = 46137344 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_10_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (160 * SEG_W_1E8)) ((160 + 16) * SEG_W_1E8) pp_10 := by
    rw [show max INIT_LIM_1E8 (160 * SEG_W_1E8) = 41943040 by decide, show (160 + 16) * SEG_W_1E8 = 46137344 by decide]
    exact hPP_10
  have h := checkSieveChunk1e8_sound (startSeg := 160) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk10.chunk_ok
  rw [show (160 + 16) * SEG_W_1E8 = 46137344 by decide, show max CHECK_FROM_1E8 (160 * SEG_W_1E8) = 41943040 by decide, show max CHECK_FROM_1E8 46137344 = 46137344 by decide] at h
  exact h

private theorem hChunk_11 :
    ChunkStateGood 50331648 SieveChunk11.psiLoOut SieveChunk11.psiHiOut SieveChunk11.lgLoOut SieveChunk11.lgHiOut ∧
    Buthe.PsiBoundOn 46137344 50331648 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (176 * SEG_W_1E8)) SieveChunk11.psiLoIn SieveChunk11.psiHiIn SieveChunk11.lgLoIn SieveChunk11.lgHiIn := by
    rw [show max INIT_LIM_1E8 (176 * SEG_W_1E8) = 46137344 by decide]
    exact hChunk_10.1
  have hOps : OddPrimesGood ((176 + 16) * SEG_W_1E8) ops_11 := by
    rw [show (176 + 16) * SEG_W_1E8 = 50331648 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_11_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (176 * SEG_W_1E8)) ((176 + 16) * SEG_W_1E8) pp_11 := by
    rw [show max INIT_LIM_1E8 (176 * SEG_W_1E8) = 46137344 by decide, show (176 + 16) * SEG_W_1E8 = 50331648 by decide]
    exact hPP_11
  have h := checkSieveChunk1e8_sound (startSeg := 176) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk11.chunk_ok
  rw [show (176 + 16) * SEG_W_1E8 = 50331648 by decide, show max CHECK_FROM_1E8 (176 * SEG_W_1E8) = 46137344 by decide, show max CHECK_FROM_1E8 50331648 = 50331648 by decide] at h
  exact h

private theorem hChunk_12 :
    ChunkStateGood 54525952 SieveChunk12.psiLoOut SieveChunk12.psiHiOut SieveChunk12.lgLoOut SieveChunk12.lgHiOut ∧
    Buthe.PsiBoundOn 50331648 54525952 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (192 * SEG_W_1E8)) SieveChunk12.psiLoIn SieveChunk12.psiHiIn SieveChunk12.lgLoIn SieveChunk12.lgHiIn := by
    rw [show max INIT_LIM_1E8 (192 * SEG_W_1E8) = 50331648 by decide]
    exact hChunk_11.1
  have hOps : OddPrimesGood ((192 + 16) * SEG_W_1E8) ops_12 := by
    rw [show (192 + 16) * SEG_W_1E8 = 54525952 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_12_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (192 * SEG_W_1E8)) ((192 + 16) * SEG_W_1E8) pp_12 := by
    rw [show max INIT_LIM_1E8 (192 * SEG_W_1E8) = 50331648 by decide, show (192 + 16) * SEG_W_1E8 = 54525952 by decide]
    exact hPP_12
  have h := checkSieveChunk1e8_sound (startSeg := 192) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk12.chunk_ok
  rw [show (192 + 16) * SEG_W_1E8 = 54525952 by decide, show max CHECK_FROM_1E8 (192 * SEG_W_1E8) = 50331648 by decide, show max CHECK_FROM_1E8 54525952 = 54525952 by decide] at h
  exact h

private theorem hChunk_13 :
    ChunkStateGood 58720256 SieveChunk13.psiLoOut SieveChunk13.psiHiOut SieveChunk13.lgLoOut SieveChunk13.lgHiOut ∧
    Buthe.PsiBoundOn 54525952 58720256 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (208 * SEG_W_1E8)) SieveChunk13.psiLoIn SieveChunk13.psiHiIn SieveChunk13.lgLoIn SieveChunk13.lgHiIn := by
    rw [show max INIT_LIM_1E8 (208 * SEG_W_1E8) = 54525952 by decide]
    exact hChunk_12.1
  have hOps : OddPrimesGood ((208 + 16) * SEG_W_1E8) ops_13 := by
    rw [show (208 + 16) * SEG_W_1E8 = 58720256 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_13_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (208 * SEG_W_1E8)) ((208 + 16) * SEG_W_1E8) pp_13 := by
    rw [show max INIT_LIM_1E8 (208 * SEG_W_1E8) = 54525952 by decide, show (208 + 16) * SEG_W_1E8 = 58720256 by decide]
    exact hPP_13
  have h := checkSieveChunk1e8_sound (startSeg := 208) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk13.chunk_ok
  rw [show (208 + 16) * SEG_W_1E8 = 58720256 by decide, show max CHECK_FROM_1E8 (208 * SEG_W_1E8) = 54525952 by decide, show max CHECK_FROM_1E8 58720256 = 58720256 by decide] at h
  exact h

private theorem hChunk_14 :
    ChunkStateGood 62914560 SieveChunk14.psiLoOut SieveChunk14.psiHiOut SieveChunk14.lgLoOut SieveChunk14.lgHiOut ∧
    Buthe.PsiBoundOn 58720256 62914560 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (224 * SEG_W_1E8)) SieveChunk14.psiLoIn SieveChunk14.psiHiIn SieveChunk14.lgLoIn SieveChunk14.lgHiIn := by
    rw [show max INIT_LIM_1E8 (224 * SEG_W_1E8) = 58720256 by decide]
    exact hChunk_13.1
  have hOps : OddPrimesGood ((224 + 16) * SEG_W_1E8) ops_14 := by
    rw [show (224 + 16) * SEG_W_1E8 = 62914560 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_14_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (224 * SEG_W_1E8)) ((224 + 16) * SEG_W_1E8) pp_14 := by
    rw [show max INIT_LIM_1E8 (224 * SEG_W_1E8) = 58720256 by decide, show (224 + 16) * SEG_W_1E8 = 62914560 by decide]
    exact hPP_14
  have h := checkSieveChunk1e8_sound (startSeg := 224) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk14.chunk_ok
  rw [show (224 + 16) * SEG_W_1E8 = 62914560 by decide, show max CHECK_FROM_1E8 (224 * SEG_W_1E8) = 58720256 by decide, show max CHECK_FROM_1E8 62914560 = 62914560 by decide] at h
  exact h

private theorem hChunk_15 :
    ChunkStateGood 67108864 SieveChunk15.psiLoOut SieveChunk15.psiHiOut SieveChunk15.lgLoOut SieveChunk15.lgHiOut ∧
    Buthe.PsiBoundOn 62914560 67108864 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (240 * SEG_W_1E8)) SieveChunk15.psiLoIn SieveChunk15.psiHiIn SieveChunk15.lgLoIn SieveChunk15.lgHiIn := by
    rw [show max INIT_LIM_1E8 (240 * SEG_W_1E8) = 62914560 by decide]
    exact hChunk_14.1
  have hOps : OddPrimesGood ((240 + 16) * SEG_W_1E8) ops_15 := by
    rw [show (240 + 16) * SEG_W_1E8 = 67108864 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_15_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (240 * SEG_W_1E8)) ((240 + 16) * SEG_W_1E8) pp_15 := by
    rw [show max INIT_LIM_1E8 (240 * SEG_W_1E8) = 62914560 by decide, show (240 + 16) * SEG_W_1E8 = 67108864 by decide]
    exact hPP_15
  have h := checkSieveChunk1e8_sound (startSeg := 240) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk15.chunk_ok
  rw [show (240 + 16) * SEG_W_1E8 = 67108864 by decide, show max CHECK_FROM_1E8 (240 * SEG_W_1E8) = 62914560 by decide, show max CHECK_FROM_1E8 67108864 = 67108864 by decide] at h
  exact h

private theorem hChunk_16 :
    ChunkStateGood 71303168 SieveChunk16.psiLoOut SieveChunk16.psiHiOut SieveChunk16.lgLoOut SieveChunk16.lgHiOut ∧
    Buthe.PsiBoundOn 67108864 71303168 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (256 * SEG_W_1E8)) SieveChunk16.psiLoIn SieveChunk16.psiHiIn SieveChunk16.lgLoIn SieveChunk16.lgHiIn := by
    rw [show max INIT_LIM_1E8 (256 * SEG_W_1E8) = 67108864 by decide]
    exact hChunk_15.1
  have hOps : OddPrimesGood ((256 + 16) * SEG_W_1E8) ops_16 := by
    rw [show (256 + 16) * SEG_W_1E8 = 71303168 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_16_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (256 * SEG_W_1E8)) ((256 + 16) * SEG_W_1E8) pp_16 := by
    rw [show max INIT_LIM_1E8 (256 * SEG_W_1E8) = 67108864 by decide, show (256 + 16) * SEG_W_1E8 = 71303168 by decide]
    exact hPP_16
  have h := checkSieveChunk1e8_sound (startSeg := 256) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk16.chunk_ok
  rw [show (256 + 16) * SEG_W_1E8 = 71303168 by decide, show max CHECK_FROM_1E8 (256 * SEG_W_1E8) = 67108864 by decide, show max CHECK_FROM_1E8 71303168 = 71303168 by decide] at h
  exact h

private theorem hChunk_17 :
    ChunkStateGood 75497472 SieveChunk17.psiLoOut SieveChunk17.psiHiOut SieveChunk17.lgLoOut SieveChunk17.lgHiOut ∧
    Buthe.PsiBoundOn 71303168 75497472 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (272 * SEG_W_1E8)) SieveChunk17.psiLoIn SieveChunk17.psiHiIn SieveChunk17.lgLoIn SieveChunk17.lgHiIn := by
    rw [show max INIT_LIM_1E8 (272 * SEG_W_1E8) = 71303168 by decide]
    exact hChunk_16.1
  have hOps : OddPrimesGood ((272 + 16) * SEG_W_1E8) ops_17 := by
    rw [show (272 + 16) * SEG_W_1E8 = 75497472 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_17_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (272 * SEG_W_1E8)) ((272 + 16) * SEG_W_1E8) pp_17 := by
    rw [show max INIT_LIM_1E8 (272 * SEG_W_1E8) = 71303168 by decide, show (272 + 16) * SEG_W_1E8 = 75497472 by decide]
    exact hPP_17
  have h := checkSieveChunk1e8_sound (startSeg := 272) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk17.chunk_ok
  rw [show (272 + 16) * SEG_W_1E8 = 75497472 by decide, show max CHECK_FROM_1E8 (272 * SEG_W_1E8) = 71303168 by decide, show max CHECK_FROM_1E8 75497472 = 75497472 by decide] at h
  exact h

private theorem hChunk_18 :
    ChunkStateGood 79691776 SieveChunk18.psiLoOut SieveChunk18.psiHiOut SieveChunk18.lgLoOut SieveChunk18.lgHiOut ∧
    Buthe.PsiBoundOn 75497472 79691776 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (288 * SEG_W_1E8)) SieveChunk18.psiLoIn SieveChunk18.psiHiIn SieveChunk18.lgLoIn SieveChunk18.lgHiIn := by
    rw [show max INIT_LIM_1E8 (288 * SEG_W_1E8) = 75497472 by decide]
    exact hChunk_17.1
  have hOps : OddPrimesGood ((288 + 16) * SEG_W_1E8) ops_18 := by
    rw [show (288 + 16) * SEG_W_1E8 = 79691776 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_18_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (288 * SEG_W_1E8)) ((288 + 16) * SEG_W_1E8) pp_18 := by
    rw [show max INIT_LIM_1E8 (288 * SEG_W_1E8) = 75497472 by decide, show (288 + 16) * SEG_W_1E8 = 79691776 by decide]
    exact hPP_18
  have h := checkSieveChunk1e8_sound (startSeg := 288) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk18.chunk_ok
  rw [show (288 + 16) * SEG_W_1E8 = 79691776 by decide, show max CHECK_FROM_1E8 (288 * SEG_W_1E8) = 75497472 by decide, show max CHECK_FROM_1E8 79691776 = 79691776 by decide] at h
  exact h

private theorem hChunk_19 :
    ChunkStateGood 83886080 SieveChunk19.psiLoOut SieveChunk19.psiHiOut SieveChunk19.lgLoOut SieveChunk19.lgHiOut ∧
    Buthe.PsiBoundOn 79691776 83886080 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (304 * SEG_W_1E8)) SieveChunk19.psiLoIn SieveChunk19.psiHiIn SieveChunk19.lgLoIn SieveChunk19.lgHiIn := by
    rw [show max INIT_LIM_1E8 (304 * SEG_W_1E8) = 79691776 by decide]
    exact hChunk_18.1
  have hOps : OddPrimesGood ((304 + 16) * SEG_W_1E8) ops_19 := by
    rw [show (304 + 16) * SEG_W_1E8 = 83886080 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_19_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (304 * SEG_W_1E8)) ((304 + 16) * SEG_W_1E8) pp_19 := by
    rw [show max INIT_LIM_1E8 (304 * SEG_W_1E8) = 79691776 by decide, show (304 + 16) * SEG_W_1E8 = 83886080 by decide]
    exact hPP_19
  have h := checkSieveChunk1e8_sound (startSeg := 304) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk19.chunk_ok
  rw [show (304 + 16) * SEG_W_1E8 = 83886080 by decide, show max CHECK_FROM_1E8 (304 * SEG_W_1E8) = 79691776 by decide, show max CHECK_FROM_1E8 83886080 = 83886080 by decide] at h
  exact h

private theorem hChunk_20 :
    ChunkStateGood 88080384 SieveChunk20.psiLoOut SieveChunk20.psiHiOut SieveChunk20.lgLoOut SieveChunk20.lgHiOut ∧
    Buthe.PsiBoundOn 83886080 88080384 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (320 * SEG_W_1E8)) SieveChunk20.psiLoIn SieveChunk20.psiHiIn SieveChunk20.lgLoIn SieveChunk20.lgHiIn := by
    rw [show max INIT_LIM_1E8 (320 * SEG_W_1E8) = 83886080 by decide]
    exact hChunk_19.1
  have hOps : OddPrimesGood ((320 + 16) * SEG_W_1E8) ops_20 := by
    rw [show (320 + 16) * SEG_W_1E8 = 88080384 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_20_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (320 * SEG_W_1E8)) ((320 + 16) * SEG_W_1E8) pp_20 := by
    rw [show max INIT_LIM_1E8 (320 * SEG_W_1E8) = 83886080 by decide, show (320 + 16) * SEG_W_1E8 = 88080384 by decide]
    exact hPP_20
  have h := checkSieveChunk1e8_sound (startSeg := 320) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk20.chunk_ok
  rw [show (320 + 16) * SEG_W_1E8 = 88080384 by decide, show max CHECK_FROM_1E8 (320 * SEG_W_1E8) = 83886080 by decide, show max CHECK_FROM_1E8 88080384 = 88080384 by decide] at h
  exact h

private theorem hChunk_21 :
    ChunkStateGood 92274688 SieveChunk21.psiLoOut SieveChunk21.psiHiOut SieveChunk21.lgLoOut SieveChunk21.lgHiOut ∧
    Buthe.PsiBoundOn 88080384 92274688 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (336 * SEG_W_1E8)) SieveChunk21.psiLoIn SieveChunk21.psiHiIn SieveChunk21.lgLoIn SieveChunk21.lgHiIn := by
    rw [show max INIT_LIM_1E8 (336 * SEG_W_1E8) = 88080384 by decide]
    exact hChunk_20.1
  have hOps : OddPrimesGood ((336 + 16) * SEG_W_1E8) ops_21 := by
    rw [show (336 + 16) * SEG_W_1E8 = 92274688 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_21_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (336 * SEG_W_1E8)) ((336 + 16) * SEG_W_1E8) pp_21 := by
    rw [show max INIT_LIM_1E8 (336 * SEG_W_1E8) = 88080384 by decide, show (336 + 16) * SEG_W_1E8 = 92274688 by decide]
    exact hPP_21
  have h := checkSieveChunk1e8_sound (startSeg := 336) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk21.chunk_ok
  rw [show (336 + 16) * SEG_W_1E8 = 92274688 by decide, show max CHECK_FROM_1E8 (336 * SEG_W_1E8) = 88080384 by decide, show max CHECK_FROM_1E8 92274688 = 92274688 by decide] at h
  exact h

private theorem hChunk_22 :
    ChunkStateGood 96468992 SieveChunk22.psiLoOut SieveChunk22.psiHiOut SieveChunk22.lgLoOut SieveChunk22.lgHiOut ∧
    Buthe.PsiBoundOn 92274688 96468992 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (352 * SEG_W_1E8)) SieveChunk22.psiLoIn SieveChunk22.psiHiIn SieveChunk22.lgLoIn SieveChunk22.lgHiIn := by
    rw [show max INIT_LIM_1E8 (352 * SEG_W_1E8) = 92274688 by decide]
    exact hChunk_21.1
  have hOps : OddPrimesGood ((352 + 16) * SEG_W_1E8) ops_22 := by
    rw [show (352 + 16) * SEG_W_1E8 = 96468992 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_22_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (352 * SEG_W_1E8)) ((352 + 16) * SEG_W_1E8) pp_22 := by
    rw [show max INIT_LIM_1E8 (352 * SEG_W_1E8) = 92274688 by decide, show (352 + 16) * SEG_W_1E8 = 96468992 by decide]
    exact hPP_22
  have h := checkSieveChunk1e8_sound (startSeg := 352) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk22.chunk_ok
  rw [show (352 + 16) * SEG_W_1E8 = 96468992 by decide, show max CHECK_FROM_1E8 (352 * SEG_W_1E8) = 92274688 by decide, show max CHECK_FROM_1E8 96468992 = 96468992 by decide] at h
  exact h

private theorem hChunk_23 :
    ChunkStateGood 100663296 SieveChunk23.psiLoOut SieveChunk23.psiHiOut SieveChunk23.lgLoOut SieveChunk23.lgHiOut ∧
    Buthe.PsiBoundOn 96468992 100663296 := by
  have hSt : ChunkStateGood (max INIT_LIM_1E8 (368 * SEG_W_1E8)) SieveChunk23.psiLoIn SieveChunk23.psiHiIn SieveChunk23.lgLoIn SieveChunk23.lgHiIn := by
    rw [show max INIT_LIM_1E8 (368 * SEG_W_1E8) = 96468992 by decide]
    exact hChunk_22.1
  have hOps : OddPrimesGood ((368 + 16) * SEG_W_1E8) ops_23 := by
    rw [show (368 + 16) * SEG_W_1E8 = 100663296 by decide]
    exact checkOddPrimesForEnd_sound (by unfold MAX_N_1E8; omega) hInitAll.2.1 ops_23_ok
  have hPP : PPValidRange (max INIT_LIM_1E8 (368 * SEG_W_1E8)) ((368 + 16) * SEG_W_1E8) pp_23 := by
    rw [show max INIT_LIM_1E8 (368 * SEG_W_1E8) = 96468992 by decide, show (368 + 16) * SEG_W_1E8 = 100663296 by decide]
    exact hPP_23
  have h := checkSieveChunk1e8_sound (startSeg := 368) (numSegs := 16) (by decide) hSt hOps hPP SieveChunk23.chunk_ok
  rw [show (368 + 16) * SEG_W_1E8 = 100663296 by decide, show max CHECK_FROM_1E8 (368 * SEG_W_1E8) = 96468992 by decide, show max CHECK_FROM_1E8 100663296 = 100663296 by decide] at h
  exact h

private theorem hCum_00 : Buthe.PsiBoundOn 11 4194304 :=
  psiBoundOn_append psiBoundOn_11_2097152 hChunk_00.2
private theorem hCum_01 : Buthe.PsiBoundOn 11 8388608 := psiBoundOn_append hCum_00 hChunk_01.2
private theorem hCum_02 : Buthe.PsiBoundOn 11 12582912 := psiBoundOn_append hCum_01 hChunk_02.2
private theorem hCum_03 : Buthe.PsiBoundOn 11 16777216 := psiBoundOn_append hCum_02 hChunk_03.2
private theorem hCum_04 : Buthe.PsiBoundOn 11 20971520 := psiBoundOn_append hCum_03 hChunk_04.2
private theorem hCum_05 : Buthe.PsiBoundOn 11 25165824 := psiBoundOn_append hCum_04 hChunk_05.2
private theorem hCum_06 : Buthe.PsiBoundOn 11 29360128 := psiBoundOn_append hCum_05 hChunk_06.2
private theorem hCum_07 : Buthe.PsiBoundOn 11 33554432 := psiBoundOn_append hCum_06 hChunk_07.2
private theorem hCum_08 : Buthe.PsiBoundOn 11 37748736 := psiBoundOn_append hCum_07 hChunk_08.2
private theorem hCum_09 : Buthe.PsiBoundOn 11 41943040 := psiBoundOn_append hCum_08 hChunk_09.2
private theorem hCum_10 : Buthe.PsiBoundOn 11 46137344 := psiBoundOn_append hCum_09 hChunk_10.2
private theorem hCum_11 : Buthe.PsiBoundOn 11 50331648 := psiBoundOn_append hCum_10 hChunk_11.2
private theorem hCum_12 : Buthe.PsiBoundOn 11 54525952 := psiBoundOn_append hCum_11 hChunk_12.2
private theorem hCum_13 : Buthe.PsiBoundOn 11 58720256 := psiBoundOn_append hCum_12 hChunk_13.2
private theorem hCum_14 : Buthe.PsiBoundOn 11 62914560 := psiBoundOn_append hCum_13 hChunk_14.2
private theorem hCum_15 : Buthe.PsiBoundOn 11 67108864 := psiBoundOn_append hCum_14 hChunk_15.2
private theorem hCum_16 : Buthe.PsiBoundOn 11 71303168 := psiBoundOn_append hCum_15 hChunk_16.2
private theorem hCum_17 : Buthe.PsiBoundOn 11 75497472 := psiBoundOn_append hCum_16 hChunk_17.2
private theorem hCum_18 : Buthe.PsiBoundOn 11 79691776 := psiBoundOn_append hCum_17 hChunk_18.2
private theorem hCum_19 : Buthe.PsiBoundOn 11 83886080 := psiBoundOn_append hCum_18 hChunk_19.2
private theorem hCum_20 : Buthe.PsiBoundOn 11 88080384 := psiBoundOn_append hCum_19 hChunk_20.2
private theorem hCum_21 : Buthe.PsiBoundOn 11 92274688 := psiBoundOn_append hCum_20 hChunk_21.2
private theorem hCum_22 : Buthe.PsiBoundOn 11 96468992 := psiBoundOn_append hCum_21 hChunk_22.2
private theorem hCum_23 : Buthe.PsiBoundOn 11 100663296 := psiBoundOn_append hCum_22 hChunk_23.2

/-- Unconditional `Buthe.PsiBoundOn 11 16777216` (`2^24`, 8× past `2,097,152`, zero RH!). -/
theorem psiBoundOn_11_16777216 : Buthe.PsiBoundOn 11 16777216 := hCum_03

/-- Unconditional `Buthe.PsiBoundOn 11 33554432` (`2^25`, 16× past `2,097,152`, zero RH!). -/
theorem psiBoundOn_11_33554432 : Buthe.PsiBoundOn 11 33554432 := hCum_07

/-- Unconditional `Buthe.PsiBoundOn 11 67108864` (`2^26`, 32× past `2,097,152`, zero RH!). -/
theorem psiBoundOn_11_67108864 : Buthe.PsiBoundOn 11 67108864 := hCum_15

/-- Unconditional `Buthe.PsiBoundOn 11 100663296` (`384 × 2^18 > 10^8`, 48× past `2,097,152`, zero RH!). -/
theorem psiBoundOn_11_100663296 : Buthe.PsiBoundOn 11 100663296 := hCum_23

/-- **Headline Unconditional Milestone (`10^8`)**: `|Chebyshev.psi x - x| ≤ 47/50 * √x` for ALL real `x ∈ (11, 10^8]`! -/
theorem psiBoundOn_11_100000000 : Buthe.PsiBoundOn 11 100000000 :=
  psiBoundOn_mono (by norm_num) (by norm_num) psiBoundOn_11_100663296

end Buthe.Opt.MidRange1e8.SieveEndToEnd
