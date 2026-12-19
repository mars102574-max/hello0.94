import Direct300.Schedule

namespace Direct300.S1894

def slice : Slice := ⟨6983242128, 6986754885, 22038188834, 22049833844, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219548 := by decide +kernel

def plan : Schedule 6983242128 6986754885 22038188834 22049833844 :=
  .leaf slice bounds.1

end Direct300.S1894
