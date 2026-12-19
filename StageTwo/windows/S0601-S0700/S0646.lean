import Direct300.Schedule

namespace Direct300.S0646

def slice : Slice := ⟨2509966300, 2513656312, 7512362881, 7523994852, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 230626 := by decide +kernel

def plan : Schedule 2509966300 2513656312 7512362881 7523994852 :=
  .leaf slice bounds.1

end Direct300.S0646
