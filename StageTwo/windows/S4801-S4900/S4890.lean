import Direct300.Schedule

namespace Direct300.S4890

def slice : Slice := ⟨17251354479, 17254720780, 56926086929, 56937730879, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210394 := by decide +kernel

def plan : Schedule 17251354479 17254720780 56926086929 56937730879 :=
  .leaf slice bounds.1

end Direct300.S4890
