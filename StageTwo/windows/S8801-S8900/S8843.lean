import Direct300.Schedule

namespace Direct300.S8843

def slice : Slice := ⟨30371661751, 30374942672, 102954618929, 102966262880, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205058 := by decide +kernel

def plan : Schedule 30371661751 30374942672 102954618929 102966262880 :=
  .leaf slice bounds.1

end Direct300.S8843
