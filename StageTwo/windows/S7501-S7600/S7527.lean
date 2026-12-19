import Direct300.Schedule

namespace Direct300.S7527

def slice : Slice := ⟨26039393269, 26042696989, 87631181513, 87642825461, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206483 := by decide +kernel

def plan : Schedule 26039393269 26042696989 87631181513 87642825461 :=
  .leaf slice bounds.1

end Direct300.S7527
