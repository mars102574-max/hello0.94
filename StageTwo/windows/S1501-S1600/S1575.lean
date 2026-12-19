import Direct300.Schedule

namespace Direct300.S1575

def slice : Slice := ⟨5858052447, 5861595077, 18323430826, 18335075833, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221415 := by decide +kernel

def plan : Schedule 5858052447 5861595077 18323430826 18335075833 :=
  .leaf slice bounds.1

end Direct300.S1575
