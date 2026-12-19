import Direct300.Schedule

namespace Direct300.S3818

def slice : Slice := ⟨13623564165, 13626967741, 44443186975, 44454831982, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212724 := by decide +kernel

def plan : Schedule 13623564165 13626967741 44443186975 44454831982 :=
  .leaf slice bounds.1

end Direct300.S3818
