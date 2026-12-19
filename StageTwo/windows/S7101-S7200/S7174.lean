import Direct300.Schedule

namespace Direct300.S7174

def slice : Slice := ⟨24871976897, 24875287474, 83520867371, 83532511320, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206912 := by decide +kernel

def plan : Schedule 24871976897 24875287474 83520867371 83532511320 :=
  .leaf slice bounds.1

end Direct300.S7174
