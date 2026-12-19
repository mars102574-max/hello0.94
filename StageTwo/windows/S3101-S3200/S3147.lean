import Direct300.Schedule

namespace Direct300.S3147

def slice : Slice := ⟨11330220912, 11333653920, 36629385648, 36641030656, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214563 := by decide +kernel

def plan : Schedule 11330220912 11333653920 36629385648 36641030656 :=
  .leaf slice bounds.1

end Direct300.S3147
