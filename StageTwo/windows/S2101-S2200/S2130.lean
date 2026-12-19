import Direct300.Schedule

namespace Direct300.S2130

def slice : Slice := ⟨7810000702, 7813494694, 24786411057, 24798056065, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218375 := by decide +kernel

def plan : Schedule 7810000702 7813494694 24786411057 24798056065 :=
  .leaf slice bounds.1

end Direct300.S2130
