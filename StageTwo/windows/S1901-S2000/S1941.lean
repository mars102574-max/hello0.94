import Direct300.Schedule

namespace Direct300.S1941

def slice : Slice := ⟨7148250826, 7151759649, 22585504276, 22597149284, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219302 := by decide +kernel

def plan : Schedule 7148250826 7151759649 22585504276 22597149284 :=
  .leaf slice bounds.1

end Direct300.S1941
