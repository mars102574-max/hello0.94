import Direct300.Schedule

namespace Direct300.S0280

def slice : Slice := ⟨1134306883, 1138160204, 3251609809, 3263270074, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 240833 := by decide +kernel

def plan : Schedule 1134306883 1138160204 3251609809 3263270074 :=
  .leaf slice bounds.1

end Direct300.S0280
