import Direct300.Schedule

namespace Direct300.S5312

def slice : Slice := ⟨18669329145, 18672683256, 61839833578, 61851477525, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209632 := by decide +kernel

def plan : Schedule 18669329145 18672683256 61839833578 61851477525 :=
  .leaf slice bounds.1

end Direct300.S5312
