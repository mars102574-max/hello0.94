import Direct300.Schedule

namespace Direct300.S3784

def slice : Slice := ⟨13507818959, 13511223886, 44047256653, 44058901662, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212808 := by decide +kernel

def plan : Schedule 13507818959 13511223886 44047256653 44058901662 :=
  .leaf slice bounds.1

end Direct300.S3784
