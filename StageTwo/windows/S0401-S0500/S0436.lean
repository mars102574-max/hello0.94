import Direct300.Schedule

namespace Direct300.S0436

def slice : Slice := ⟨1728125512, 1731886326, 5069649261, 5081281232, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 235051 := by decide +kernel

def plan : Schedule 1728125512 1731886326 5069649261 5081281232 :=
  .leaf slice bounds.1

end Direct300.S0436
