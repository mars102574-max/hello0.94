import Direct300.Schedule

namespace Direct300.S5795

def slice : Slice := ⟨20286250481, 20289591869, 67463861142, 67475505089, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208837 := by decide +kernel

def plan : Schedule 20286250481 20289591869 67463861142 67475505089 :=
  .leaf slice bounds.1

end Direct300.S5795
