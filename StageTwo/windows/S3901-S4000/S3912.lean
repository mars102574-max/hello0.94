import Direct300.Schedule

namespace Direct300.S3912

def slice : Slice := ⟨13943328987, 13946728894, 45537817860, 45549462867, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212495 := by decide +kernel

def plan : Schedule 13943328987 13946728894 45537817860 45549462867 :=
  .leaf slice bounds.1

end Direct300.S3912
