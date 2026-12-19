import Direct300.Schedule

namespace Direct300.S5768

def slice : Slice := ⟨20196023467, 20199365536, 67149474506, 67161118455, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208880 := by decide +kernel

def plan : Schedule 20196023467 20199365536 67149474506 67161118455 :=
  .leaf slice bounds.1

end Direct300.S5768
