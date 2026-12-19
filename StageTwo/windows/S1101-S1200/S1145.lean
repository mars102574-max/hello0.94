import Direct300.Schedule

namespace Direct300.S1145

def slice : Slice := ⟨4324189355, 4327780791, 13316715721, 13328347691, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224465 := by decide +kernel

def plan : Schedule 4324189355 4327780791 13316715721 13328347691 :=
  .leaf slice bounds.1

end Direct300.S1145
