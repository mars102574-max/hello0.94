import Direct300.Schedule

namespace Direct300.S3834

def slice : Slice := ⟨13678016648, 13681419593, 44629507125, 44641152135, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212685 := by decide +kernel

def plan : Schedule 13678016648 13681419593 44629507125 44641152135 :=
  .leaf slice bounds.1

end Direct300.S3834
