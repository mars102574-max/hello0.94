import Direct300.Schedule

namespace Direct300.S2057

def slice : Slice := ⟨7554735130, 7558234674, 23936325370, 23947970378, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218722 := by decide +kernel

def plan : Schedule 7554735130 7558234674 23936325370 23947970378 :=
  .leaf slice bounds.1

end Direct300.S2057
