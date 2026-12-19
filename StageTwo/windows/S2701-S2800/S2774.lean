import Direct300.Schedule

namespace Direct300.S2774

def slice : Slice := ⟨10046148877, 10049601366, 32285797131, 32297442138, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215781 := by decide +kernel

def plan : Schedule 10046148877 10049601366 32285797131 32297442138 :=
  .leaf slice bounds.1

end Direct300.S2774
