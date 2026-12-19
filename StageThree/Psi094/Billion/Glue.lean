import Psi094.Billion.Book
import Psi094.Billion.Checkpoint
import Psi094.Billion.NarrowSound
import Opt.MidRange1e8.SieveEndToEnd

namespace Psi094.Billion

open Buthe.Opt.FullRHAnalytic Buthe.Opt.Stage3MidRangeKernel
open Buthe.Opt.MidRange1e8 Buthe.Opt.MidRange1e8.SieveSound
open Buthe.Opt.MidRange1e8.SieveKernel Psi094.Billion.Data

/-- A certified enclosure at the right endpoint and the entire bound up to it. -/
def Prefix (b pl ph ll lh : ℕ) : Prop :=
  ChunkStateGood b pl ph ll lh ∧ Buthe.PsiBoundOn 11 b

theorem initial : Prefix 100663296 110677382439060275836 110677682547234903985
    20261021288583 20261024756697 :=
  ⟨Checkpoint.atStart, SieveEndToEnd.psiBoundOn_11_100663296⟩

theorem advance (a z pl ph ll lh ql qh ml mh seg cnt : ℕ) (pp : List PPEntry)
    (ha : seg * SEG_W_1E8 = a) (hz : (seg + cnt) * SEG_W_1E8 = z)
    (hI : INIT_LIM_1E8 ≤ a) (hC : CHECK_FROM_1E8 ≤ a)
    (hZ : CHECK_FROM_1E8 ≤ z) (hS : z ≤ stop)
    (hpre : Prefix a pl ph ll lh) (hpow : PPValidRange a z pp)
    (hstep :
      ChunkStateGood (max INIT_LIM_1E8 (seg * SEG_W_1E8)) pl ph ll lh →
      OddPrimesGood ((seg + cnt) * SEG_W_1E8) (trim z ps) →
      PPValidRange (max INIT_LIM_1E8 (seg * SEG_W_1E8)) ((seg + cnt) * SEG_W_1E8) pp →
      ChunkStateGood ((seg + cnt) * SEG_W_1E8) ql qh ml mh ∧
      Buthe.PsiBoundOn (max CHECK_FROM_1E8 (seg * SEG_W_1E8))
        (max CHECK_FROM_1E8 ((seg + cnt) * SEG_W_1E8))) :
    Prefix z ql qh ml mh := by
  rw [ha, hz, max_eq_right hI, max_eq_right hC, max_eq_right hZ] at hstep
  obtain ⟨state, bound⟩ := hstep hpre.1 (trim_good hS primes_ok) hpow
  exact ⟨state, psiBoundOn_append hpre.2 bound⟩

end Psi094.Billion
