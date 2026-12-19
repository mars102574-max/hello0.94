import Direct300.Schedule

namespace Direct300.S3403

def slice : Slice := ⟨12207523245, 12210944284, 39610508061, 39622153070, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213815 := by decide +kernel

def plan : Schedule 12207523245 12210944284 39610508061 39622153070 :=
  .leaf slice bounds.1

end Direct300.S3403
