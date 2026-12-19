import Direct300.Schedule

namespace Direct300.S1600

def slice : Slice := ⟨5946587279, 5950127339, 18614556062, 18626201069, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221254 := by decide +kernel

def plan : Schedule 5946587279 5950127339 18614556062 18626201069 :=
  .leaf slice bounds.1

end Direct300.S1600
