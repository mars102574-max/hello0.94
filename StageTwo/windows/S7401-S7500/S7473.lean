import Direct300.Schedule

namespace Direct300.S7473

def slice : Slice := ⟨25860964196, 25864268943, 87002408242, 87014052194, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206547 := by decide +kernel

def plan : Schedule 25860964196 25864268943 87002408242 87014052194 :=
  .leaf slice bounds.1

end Direct300.S7473
