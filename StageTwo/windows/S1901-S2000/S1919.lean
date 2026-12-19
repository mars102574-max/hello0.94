import Direct300.Schedule

namespace Direct300.S1919

def slice : Slice := ⟨7071035724, 7074546376, 22329314066, 22340959078, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 219416 := by decide +kernel

def plan : Schedule 7071035724 7074546376 22329314066 22340959078 :=
  .leaf slice bounds.1

end Direct300.S1919
