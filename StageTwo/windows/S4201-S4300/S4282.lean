import Direct300.Schedule

namespace Direct300.S4282

def slice : Slice := ⟨15198751151, 15202137494, 49846471348, 49858116355, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211647 := by decide +kernel

def plan : Schedule 15198751151 15202137494 49846471348 49858116355 :=
  .leaf slice bounds.1

end Direct300.S4282
