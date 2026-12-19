import Direct300.Schedule

namespace Direct300.S7354

def slice : Slice := ⟨25467562403, 25470869439, 85616778265, 85628422215, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206690 := by decide +kernel

def plan : Schedule 25467562403 25470869439 85616778265 85628422215 :=
  .leaf slice bounds.1

end Direct300.S7354
