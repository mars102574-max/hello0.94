import Direct300.Schedule

namespace Direct300.S3864

def slice : Slice := ⟨13780087920, 13783489688, 44978857408, 44990502415, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212611 := by decide +kernel

def plan : Schedule 13780087920 13783489688 44978857408 44990502415 :=
  .leaf slice bounds.1

end Direct300.S3864
