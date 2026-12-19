import Direct300.Schedule

namespace Direct300.S2174

def slice : Slice := ⟨7963666280, 7967157025, 25298791472, 25310436481, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218172 := by decide +kernel

def plan : Schedule 7963666280 7967157025 25298791472 25310436481 :=
  .leaf slice bounds.1

end Direct300.S2174
