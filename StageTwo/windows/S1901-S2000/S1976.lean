import Direct300.Schedule

namespace Direct300.S1976

def slice : Slice := ⟨7271010835, 7274516797, 22993079605, 23004724616, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219123 := by decide +kernel

def plan : Schedule 7271010835 7274516797 22993079605 23004724616 :=
  .leaf slice bounds.1

end Direct300.S1976
