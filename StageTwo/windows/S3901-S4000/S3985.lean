import Direct300.Schedule

namespace Direct300.S3985

def slice : Slice := ⟨14191421691, 14194818815, 46387903548, 46399548558, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212321 := by decide +kernel

def plan : Schedule 14191421691 14194818815 46387903548 46399548558 :=
  .leaf slice bounds.1

end Direct300.S3985
