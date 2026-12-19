import Direct300.Schedule

namespace Direct300.S7158

def slice : Slice := ⟨24819004952, 24822315849, 83334564179, 83346208131, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206932 := by decide +kernel

def plan : Schedule 24819004952 24822315849 83334564179 83346208131 :=
  .leaf slice bounds.1

end Direct300.S7158
