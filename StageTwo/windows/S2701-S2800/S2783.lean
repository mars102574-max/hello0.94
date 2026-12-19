import Direct300.Schedule

namespace Direct300.S2783

def slice : Slice := ⟨10077219272, 10080671258, 32390602216, 32402247222, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 215750 := by decide +kernel

def plan : Schedule 10077219272 10080671258 32390602216 32402247222 :=
  .leaf slice bounds.1

end Direct300.S2783
