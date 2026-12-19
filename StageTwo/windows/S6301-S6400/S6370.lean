import Direct300.Schedule

namespace Direct300.S6370

def slice : Slice := ⟨22203542751, 22206870415, 74159132051, 74170775998, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207979 := by decide +kernel

def plan : Schedule 22203542751 22206870415 74159132051 74170775998 :=
  .leaf slice bounds.1

end Direct300.S6370
