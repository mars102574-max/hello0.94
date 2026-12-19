import Direct300.Schedule

namespace Direct300.S3665

def slice : Slice := ⟨13102344113, 13105753876, 42661500528, 42673145538, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213111 := by decide +kernel

def plan : Schedule 13102344113 13105753876 42661500528 42673145538 :=
  .leaf slice bounds.1

end Direct300.S3665
