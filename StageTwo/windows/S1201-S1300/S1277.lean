import Direct300.Schedule

namespace Direct300.S1277

def slice : Slice := ⟨4797374498, 4800951713, 14853218015, 14864863024, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223576 := by decide +kernel

def plan : Schedule 4797374498 4800951713 14853218015 14864863024 :=
  .leaf slice bounds.1

end Direct300.S1277
