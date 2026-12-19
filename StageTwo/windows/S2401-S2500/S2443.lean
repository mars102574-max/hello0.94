import Direct300.Schedule

namespace Direct300.S2443

def slice : Slice := ⟨8900156789, 8903629120, 28431299009, 28442944018, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217021 := by decide +kernel

def plan : Schedule 8900156789 8903629120 28431299009 28442944018 :=
  .leaf slice bounds.1

end Direct300.S2443
