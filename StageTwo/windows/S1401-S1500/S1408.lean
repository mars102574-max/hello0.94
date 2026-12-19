import Direct300.Schedule

namespace Direct300.S1408

def slice : Slice := ⟨5264918848, 5268479878, 16378714251, 16390359259, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222565 := by decide +kernel

def plan : Schedule 5264918848 5268479878 16378714251 16390359259 :=
  .leaf slice bounds.1

end Direct300.S1408
