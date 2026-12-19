import Direct300.Schedule

namespace Direct300.S7295

def slice : Slice := ⟨25272412823, 25275721009, 84929785249, 84941429198, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206762 := by decide +kernel

def plan : Schedule 25272412823 25275721009 84929785249 84941429198 :=
  .leaf slice bounds.1

end Direct300.S7295
