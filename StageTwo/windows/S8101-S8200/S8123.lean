import Direct300.Schedule

namespace Direct300.S8123

def slice : Slice := ⟨28005146845, 28008439744, 94570975357, 94582619306, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205807 := by decide +kernel

def plan : Schedule 28005146845 28008439744 94570975357 94582619306 :=
  .leaf slice bounds.1

end Direct300.S8123
