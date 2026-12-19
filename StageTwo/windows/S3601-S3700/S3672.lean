import Direct300.Schedule

namespace Direct300.S3672

def slice : Slice := ⟨13126211587, 13129621061, 42743015597, 42754660606, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213093 := by decide +kernel

def plan : Schedule 13126211587 13129621061 42743015597 42754660606 :=
  .leaf slice bounds.1

end Direct300.S3672
