import Direct300.Schedule

namespace Direct300.S2158

def slice : Slice := ⟨7907804407, 7911296324, 25112471324, 25124116331, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218245 := by decide +kernel

def plan : Schedule 7907804407 7911296324 25112471324 25124116331 :=
  .leaf slice bounds.1

end Direct300.S2158
