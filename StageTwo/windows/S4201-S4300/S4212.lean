import Direct300.Schedule

namespace Direct300.S4212

def slice : Slice := ⟨14961619824, 14965008634, 49031320687, 49042965699, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211801 := by decide +kernel

def plan : Schedule 14961619824 14965008634 49031320687 49042965699 :=
  .leaf slice bounds.1

end Direct300.S4212
