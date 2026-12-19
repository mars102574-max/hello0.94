import Direct300.Schedule

namespace Direct300.S4940

def slice : Slice := ⟨17419632650, 17422997448, 57508284399, 57519928347, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210300 := by decide +kernel

def plan : Schedule 17419632650 17422997448 57508284399 57519928347 :=
  .leaf slice bounds.1

end Direct300.S4940
