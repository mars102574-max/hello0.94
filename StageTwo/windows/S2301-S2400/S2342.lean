import Direct300.Schedule

namespace Direct300.S2342

def slice : Slice := ⟨8549115164, 8552594137, 27255153058, 27266798066, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217436 := by decide +kernel

def plan : Schedule 8549115164 8552594137 27255153058 27266798066 :=
  .leaf slice bounds.1

end Direct300.S2342
