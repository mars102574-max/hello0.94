import Direct300.Schedule

namespace Direct300.S3092

def slice : Slice := ⟨11141329825, 11144765543, 35988910128, 36000555138, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214733 := by decide +kernel

def plan : Schedule 11141329825 11144765543 35988910128 36000555138 :=
  .leaf slice bounds.1

end Direct300.S3092
