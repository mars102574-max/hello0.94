import Direct300.Schedule

namespace Direct300.S5296

def slice : Slice := ⟨18615659598, 18619014152, 61653530387, 61665174335, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209660 := by decide +kernel

def plan : Schedule 18615659598 18619014152 61653530387 61665174335 :=
  .leaf slice bounds.1

end Direct300.S5296
