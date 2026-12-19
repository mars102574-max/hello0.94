import Direct300.Schedule

namespace Direct300.S3466

def slice : Slice := ⟨12422961754, 12426379997, 40344143655, 40355788662, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213641 := by decide +kernel

def plan : Schedule 12422961754 12426379997 40344143655 40355788662 :=
  .leaf slice bounds.1

end Direct300.S3466
