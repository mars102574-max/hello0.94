import Direct300.Schedule

namespace Direct300.S5074

def slice : Slice := ⟨17870251861, 17873612713, 59068573618, 59080217570, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210054 := by decide +kernel

def plan : Schedule 17870251861 17873612713 59068573618 59080217570 :=
  .leaf slice bounds.1

end Direct300.S5074
