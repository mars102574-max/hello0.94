import Direct300.Schedule

namespace Direct300.S1899

def slice : Slice := ⟨7000805065, 7004317398, 22096413881, 22108058888, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219521 := by decide +kernel

def plan : Schedule 7000805065 7004317398 22096413881 22108058888 :=
  .leaf slice bounds.1

end Direct300.S1899
