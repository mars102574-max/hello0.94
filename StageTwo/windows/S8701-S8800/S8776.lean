import Direct300.Schedule

namespace Direct300.S8776

def slice : Slice := ⟨30151803771, 30155085760, 102174474320, 102186118267, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205125 := by decide +kernel

def plan : Schedule 30151803771 30155085760 102174474320 102186118267 :=
  .leaf slice bounds.1

end Direct300.S8776
