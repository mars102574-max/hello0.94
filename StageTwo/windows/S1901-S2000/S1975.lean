import Direct300.Schedule

namespace Direct300.S1975

def slice : Slice := ⟨7267504793, 7271010835, 22981434597, 22993079605, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219128 := by decide +kernel

def plan : Schedule 7267504793 7271010835 22981434597 22993079605 :=
  .leaf slice bounds.1

end Direct300.S1975
