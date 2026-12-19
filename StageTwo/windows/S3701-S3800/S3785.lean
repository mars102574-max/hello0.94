import Direct300.Schedule

namespace Direct300.S3785

def slice : Slice := ⟨13511223886, 13514628774, 44058901662, 44070546672, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212806 := by decide +kernel

def plan : Schedule 13511223886 13514628774 44058901662 44070546672 :=
  .leaf slice bounds.1

end Direct300.S3785
