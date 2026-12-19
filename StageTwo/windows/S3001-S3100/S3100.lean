import Direct300.Schedule

namespace Direct300.S3100

def slice : Slice := ⟨11168814177, 11172249497, 36082070204, 36093715211, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214708 := by decide +kernel

def plan : Schedule 11168814177 11172249497 36082070204 36093715211 :=
  .leaf slice bounds.1

end Direct300.S3100
