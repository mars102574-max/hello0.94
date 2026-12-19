import Direct300.Schedule

namespace Direct300.S2705

def slice : Slice := ⟨9807790656, 9811247061, 31482291479, 31493936487, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216026 := by decide +kernel

def plan : Schedule 9807790656 9811247061 31482291479 31493936487 :=
  .leaf slice bounds.1

end Direct300.S2705
