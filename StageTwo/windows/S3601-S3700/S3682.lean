import Direct300.Schedule

namespace Direct300.S3682

def slice : Slice := ⟨13160304471, 13163713533, 42859465691, 42871110701, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213067 := by decide +kernel

def plan : Schedule 13160304471 13163713533 42859465691 42871110701 :=
  .leaf slice bounds.1

end Direct300.S3682
