import Direct300.Schedule

namespace Direct300.S5771

def slice : Slice := ⟨20206049599, 20209391592, 67184406357, 67196050304, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208875 := by decide +kernel

def plan : Schedule 20206049599 20209391592 67184406357 67196050304 :=
  .leaf slice bounds.1

end Direct300.S5771
