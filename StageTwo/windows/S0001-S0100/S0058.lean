import Direct300.Schedule

namespace Direct300.S0058

def slice : Slice := ⟨254110826, 258217858, 667932386, 679386661, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 256690 := by decide +kernel

def plan : Schedule 254110826 258217858 667932386 679386661 :=
  .leaf slice bounds.1

end Direct300.S0058
