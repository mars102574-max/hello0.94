import Direct300.Schedule

namespace Direct300.S1866

def slice : Slice := ⟨6884850312, 6888365463, 21712128569, 21723773578, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219697 := by decide +kernel

def plan : Schedule 6884850312 6888365463 21712128569 21723773578 :=
  .leaf slice bounds.1

end Direct300.S1866
