import Direct300.Schedule

namespace Direct300.S6034

def slice : Slice := ⟨21084137975, 21087473487, 70246765048, 70258408996, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208470 := by decide +kernel

def plan : Schedule 21084137975 21087473487 70246765048 70258408996 :=
  .leaf slice bounds.1

end Direct300.S6034
