import Direct300.Schedule

namespace Direct300.S5825

def slice : Slice := ⟨20386481230, 20389821867, 67813179622, 67824823571, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208790 := by decide +kernel

def plan : Schedule 20386481230 20389821867 67813179622 67824823571 :=
  .leaf slice bounds.1

end Direct300.S5825
