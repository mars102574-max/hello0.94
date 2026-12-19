import Direct300.Schedule

namespace Direct300.S7101

def slice : Slice := ⟨24630250727, 24633562768, 82670859063, 82682503014, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207003 := by decide +kernel

def plan : Schedule 24630250727 24633562768 82670859063 82682503014 :=
  .leaf slice bounds.1

end Direct300.S7101
