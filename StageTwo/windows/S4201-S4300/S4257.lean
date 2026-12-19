import Direct300.Schedule

namespace Direct300.S4257

def slice : Slice := ⟨15114081193, 15117468412, 49555346111, 49566991121, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211702 := by decide +kernel

def plan : Schedule 15114081193 15117468412 49555346111 49566991121 :=
  .leaf slice bounds.1

end Direct300.S4257
