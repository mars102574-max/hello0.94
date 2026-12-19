import Direct300.Schedule

namespace Direct300.S3861

def slice : Slice := ⟨13769882379, 13773284265, 44943922380, 44955567389, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212618 := by decide +kernel

def plan : Schedule 13769882379 13773284265 44943922380 44955567389 :=
  .leaf slice bounds.1

end Direct300.S3861
