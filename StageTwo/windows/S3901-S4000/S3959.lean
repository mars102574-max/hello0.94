import Direct300.Schedule

namespace Direct300.S3959

def slice : Slice := ⟨14103083185, 14106481294, 46085133302, 46096778311, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212382 := by decide +kernel

def plan : Schedule 14103083185 14106481294 46085133302 46096778311 :=
  .leaf slice bounds.1

end Direct300.S3959
