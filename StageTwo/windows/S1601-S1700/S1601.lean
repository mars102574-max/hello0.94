import Direct300.Schedule

namespace Direct300.S1601

def slice : Slice := ⟨5950127339, 5953667298, 18626201069, 18637846081, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221248 := by decide +kernel

def plan : Schedule 5950127339 5953667298 18626201069 18637846081 :=
  .leaf slice bounds.1

end Direct300.S1601
