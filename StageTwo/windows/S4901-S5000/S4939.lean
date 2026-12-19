import Direct300.Schedule

namespace Direct300.S4939

def slice : Slice := ⟨17416267821, 17419632650, 57496640447, 57508284399, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210302 := by decide +kernel

def plan : Schedule 17416267821 17419632650 57496640447 57508284399 :=
  .leaf slice bounds.1

end Direct300.S4939
