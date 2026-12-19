import Direct300.Schedule

namespace Direct300.S1703

def slice : Slice := ⟨6310690112, 6314220026, 19813992032, 19825637042, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220620 := by decide +kernel

def plan : Schedule 6310690112 6314220026 19813992032 19825637042 :=
  .leaf slice bounds.1

end Direct300.S1703
