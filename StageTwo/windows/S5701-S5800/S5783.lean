import Direct300.Schedule

namespace Direct300.S5783

def slice : Slice := ⟨20246151854, 20249493544, 67324133749, 67335777696, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208856 := by decide +kernel

def plan : Schedule 20246151854 20249493544 67324133749 67335777696 :=
  .leaf slice bounds.1

end Direct300.S5783
