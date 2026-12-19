import Direct300.Schedule

namespace Direct300.S3847

def slice : Slice := ⟨13722251866, 13725654300, 44780892248, 44792537257, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212653 := by decide +kernel

def plan : Schedule 13722251866 13725654300 44780892248 44792537257 :=
  .leaf slice bounds.1

end Direct300.S3847
