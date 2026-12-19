import Direct300.Schedule

namespace Direct300.S8095

def slice : Slice := ⟨27912938586, 27916231974, 94244944773, 94256588722, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205837 := by decide +kernel

def plan : Schedule 27912938586 27916231974 94244944773 94256588722 :=
  .leaf slice bounds.1

end Direct300.S8095
