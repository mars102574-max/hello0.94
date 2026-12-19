import Direct300.Schedule

namespace Direct300.S1940

def slice : Slice := ⟨7144741919, 7148250826, 22573859265, 22585504276, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219307 := by decide +kernel

def plan : Schedule 7144741919 7148250826 22573859265 22585504276 :=
  .leaf slice bounds.1

end Direct300.S1940
