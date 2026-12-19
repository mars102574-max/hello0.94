import Direct300.Schedule

namespace Direct300.S2024

def slice : Slice := ⟨7439206425, 7442708550, 23552040057, 23563685067, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218883 := by decide +kernel

def plan : Schedule 7439206425 7442708550 23552040057 23563685067 :=
  .leaf slice bounds.1

end Direct300.S2024
