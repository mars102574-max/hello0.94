import Direct300.Schedule

namespace Direct300.S8745

def slice : Slice := ⟨30050054129, 30053336617, 101813511888, 101825155838, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205156 := by decide +kernel

def plan : Schedule 30050054129 30053336617 101813511888 101825155838 :=
  .leaf slice bounds.1

end Direct300.S8745
