import Direct300.Schedule

namespace Direct300.S1900

def slice : Slice := ⟨7004317398, 7007829647, 22108058888, 22119703899, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219516 := by decide +kernel

def plan : Schedule 7004317398 7007829647 22108058888 22119703899 :=
  .leaf slice bounds.1

end Direct300.S1900
