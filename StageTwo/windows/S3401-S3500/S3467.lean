import Direct300.Schedule

namespace Direct300.S3467

def slice : Slice := ⟨12426379997, 12429798197, 40355788662, 40367433673, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213638 := by decide +kernel

def plan : Schedule 12426379997 12429798197 40355788662 40367433673 :=
  .leaf slice bounds.1

end Direct300.S3467
