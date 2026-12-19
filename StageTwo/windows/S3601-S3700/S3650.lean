import Direct300.Schedule

namespace Direct300.S3650

def slice : Slice := ⟨13051192699, 13054603083, 42486825390, 42498470397, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213149 := by decide +kernel

def plan : Schedule 13051192699 13054603083 42486825390 42498470397 :=
  .leaf slice bounds.1

end Direct300.S3650
