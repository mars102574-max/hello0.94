import Direct300.Schedule

namespace Direct300.S3984

def slice : Slice := ⟨14188024529, 14191421691, 46376258537, 46387903548, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212323 := by decide +kernel

def plan : Schedule 14188024529 14191421691 46376258537 46387903548 :=
  .leaf slice bounds.1

end Direct300.S3984
