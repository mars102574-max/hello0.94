import Direct300.Schedule

namespace Direct300.S8304

def slice : Slice := ⟨28600879970, 28604169753, 96678530197, 96690174148, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205612 := by decide +kernel

def plan : Schedule 28600879970 28604169753 96678530197 96690174148 :=
  .leaf slice bounds.1

end Direct300.S8304
