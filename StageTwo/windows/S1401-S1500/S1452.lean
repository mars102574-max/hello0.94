import Direct300.Schedule

namespace Direct300.S1452

def slice : Slice := ⟨5421494553, 5425050513, 16891094665, 16902739674, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222248 := by decide +kernel

def plan : Schedule 5421494553 5425050513 16891094665 16902739674 :=
  .leaf slice bounds.1

end Direct300.S1452
