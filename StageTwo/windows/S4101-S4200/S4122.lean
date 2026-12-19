import Direct300.Schedule

namespace Direct300.S4122

def slice : Slice := ⟨14656480265, 14659872311, 47983269840, 47994914848, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212003 := by decide +kernel

def plan : Schedule 14656480265 14659872311 47983269840 47994914848 :=
  .leaf slice bounds.1

end Direct300.S4122
