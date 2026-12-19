import Direct300.Schedule

namespace Direct300.S1464

def slice : Slice := ⟨5464158619, 5467713226, 17030834778, 17042479789, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222163 := by decide +kernel

def plan : Schedule 5464158619 5467713226 17030834778 17042479789 :=
  .leaf slice bounds.1

end Direct300.S1464
