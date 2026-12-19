import Direct300.Schedule

namespace Direct300.S2711

def slice : Slice := ⟨9828528226, 9831984286, 31552161538, 31563806545, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216004 := by decide +kernel

def plan : Schedule 9828528226 9831984286 31552161538 31563806545 :=
  .leaf slice bounds.1

end Direct300.S2711
