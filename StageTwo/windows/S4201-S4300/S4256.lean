import Direct300.Schedule

namespace Direct300.S4256

def slice : Slice := ⟨15110693939, 15114081193, 49543701104, 49555346111, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211704 := by decide +kernel

def plan : Schedule 15110693939 15114081193 49543701104 49555346111 :=
  .leaf slice bounds.1

end Direct300.S4256
