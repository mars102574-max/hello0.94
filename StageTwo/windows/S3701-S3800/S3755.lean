import Direct300.Schedule

namespace Direct300.S3755

def slice : Slice := ⟨13409058637, 13412464727, 43709551380, 43721196387, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212881 := by decide +kernel

def plan : Schedule 13409058637 13412464727 43709551380 43721196387 :=
  .leaf slice bounds.1

end Direct300.S3755
