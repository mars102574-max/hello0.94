import Direct300.Schedule

namespace Direct300.S5546

def slice : Slice := ⟨19453449915, 19456797713, 64564517738, 64576161689, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209238 := by decide +kernel

def plan : Schedule 19453449915 19456797713 64564517738 64576161689 :=
  .leaf slice bounds.1

end Direct300.S5546
