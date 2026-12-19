import Direct300.Schedule

namespace Direct300.S8838

def slice : Slice := ⟨30355256910, 30358537910, 102896399182, 102908043132, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205063 := by decide +kernel

def plan : Schedule 30355256910 30358537910 102896399182 102908043132 :=
  .leaf slice bounds.1

end Direct300.S8838
