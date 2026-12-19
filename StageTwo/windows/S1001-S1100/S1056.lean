import Direct300.Schedule

namespace Direct300.S1056

def slice : Slice := ⟨4003947381, 4007552441, 12281470427, 12293102395, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 225317 := by decide +kernel

def plan : Schedule 4003947381 4007552441 12281470427 12293102395 :=
  .leaf slice bounds.1

end Direct300.S1056
