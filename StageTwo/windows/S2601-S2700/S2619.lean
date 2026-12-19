import Direct300.Schedule

namespace Direct300.S2619

def slice : Slice := ⟨9510322035, 9513783475, 30480820668, 30492465676, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216340 := by decide +kernel

def plan : Schedule 9510322035 9513783475 30480820668 30492465676 :=
  .leaf slice bounds.1

end Direct300.S2619
