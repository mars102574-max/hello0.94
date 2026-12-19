import Direct300.Schedule

namespace Direct300.S1409

def slice : Slice := ⟨5268479878, 5272040792, 16390359259, 16402004271, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 222558 := by decide +kernel

def plan : Schedule 5268479878 5272040792 16390359259 16402004271 :=
  .leaf slice bounds.1

end Direct300.S1409
