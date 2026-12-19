import Direct300.Schedule

namespace Direct300.S3838

def slice : Slice := ⟨13691628191, 13695030979, 44676087160, 44687732171, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212675 := by decide +kernel

def plan : Schedule 13691628191 13695030979 44676087160 44687732171 :=
  .leaf slice bounds.1

end Direct300.S3838
