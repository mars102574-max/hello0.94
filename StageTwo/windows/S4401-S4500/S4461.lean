import Direct300.Schedule

namespace Direct300.S4461

def slice : Slice := ⟨15804330914, 15807710838, 51930832632, 51942476582, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211246 := by decide +kernel

def plan : Schedule 15804330914 15807710838 51930832632 51942476582 :=
  .leaf slice bounds.1

end Direct300.S4461
