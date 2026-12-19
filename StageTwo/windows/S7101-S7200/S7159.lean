import Direct300.Schedule

namespace Direct300.S7159

def slice : Slice := ⟨24822315849, 24825626725, 83346208131, 83357852079, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206930 := by decide +kernel

def plan : Schedule 24822315849 24825626725 83346208131 83357852079 :=
  .leaf slice bounds.1

end Direct300.S7159
