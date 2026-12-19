import Direct300.Schedule

namespace Direct300.S2442

def slice : Slice := ⟨8896684394, 8900156789, 28419654000, 28431299009, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217025 := by decide +kernel

def plan : Schedule 8896684394 8900156789 28419654000 28431299009 :=
  .leaf slice bounds.1

end Direct300.S2442
