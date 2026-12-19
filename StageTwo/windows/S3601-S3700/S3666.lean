import Direct300.Schedule

namespace Direct300.S3666

def slice : Slice := ⟨13105753876, 13109163598, 42673145538, 42684790549, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213108 := by decide +kernel

def plan : Schedule 13105753876 13109163598 42673145538 42684790549 :=
  .leaf slice bounds.1

end Direct300.S3666
