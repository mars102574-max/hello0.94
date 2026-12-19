import Direct300.Schedule

namespace Direct300.S2750

def slice : Slice := ⟨9963272276, 9966726115, 32006316905, 32017961912, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215865 := by decide +kernel

def plan : Schedule 9963272276 9966726115 32006316905 32017961912 :=
  .leaf slice bounds.1

end Direct300.S2750
