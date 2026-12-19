import Direct300.Schedule

namespace Direct300.S3982

def slice : Slice := ⟨14181230092, 14184627329, 46352968518, 46364613527, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212328 := by decide +kernel

def plan : Schedule 14181230092 14184627329 46352968518 46364613527 :=
  .leaf slice bounds.1

end Direct300.S3982
