import Direct300.Schedule

namespace Direct300.S1616

def slice : Slice := ⟨6003216056, 6006754494, 18800876212, 18812521219, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221153 := by decide +kernel

def plan : Schedule 6003216056 6006754494 18800876212 18812521219 :=
  .leaf slice bounds.1

end Direct300.S1616
