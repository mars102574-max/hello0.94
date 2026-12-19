import Direct300.Schedule

namespace Direct300.S4462

def slice : Slice := ⟨15807710838, 15811090729, 51942476582, 51954120532, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211244 := by decide +kernel

def plan : Schedule 15807710838 15811090729 51942476582 51954120532 :=
  .leaf slice bounds.1

end Direct300.S4462
