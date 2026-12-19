import Direct300.Schedule

namespace Direct300.S5143

def slice : Slice := ⟨18102082808, 18105441670, 59872006129, 59883650077, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209929 := by decide +kernel

def plan : Schedule 18102082808 18105441670 59872006129 59883650077 :=
  .leaf slice bounds.1

end Direct300.S5143
