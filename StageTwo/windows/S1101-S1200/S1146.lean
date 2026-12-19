import Direct300.Schedule

namespace Direct300.S1146

def slice : Slice := ⟨4327780791, 4331372080, 13328347691, 13339979660, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224456 := by decide +kernel

def plan : Schedule 4327780791 4331372080 13328347691 13339979660 :=
  .leaf slice bounds.1

end Direct300.S1146
