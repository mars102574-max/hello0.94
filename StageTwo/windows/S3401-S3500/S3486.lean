import Direct300.Schedule

namespace Direct300.S3486

def slice : Slice := ⟨12491318294, 12494735662, 40577043842, 40588688854, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213586 := by decide +kernel

def plan : Schedule 12491318294 12494735662 40577043842 40588688854 :=
  .leaf slice bounds.1

end Direct300.S3486
