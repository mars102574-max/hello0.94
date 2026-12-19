import Direct300.Schedule

namespace Direct300.S8951

def slice : Slice := ⟨30725909737, 30729188952, 104212165466, 104223809415, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204951 := by decide +kernel

def plan : Schedule 30725909737 30729188952 104212165466 104223809415 :=
  .leaf slice bounds.1

end Direct300.S8951
