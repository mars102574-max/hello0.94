import Direct300.Schedule

namespace Direct300.S3958

def slice : Slice := ⟨14099685038, 14103083185, 46073488293, 46085133302, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212385 := by decide +kernel

def plan : Schedule 14099685038 14103083185 46073488293 46085133302 :=
  .leaf slice bounds.1

end Direct300.S3958
