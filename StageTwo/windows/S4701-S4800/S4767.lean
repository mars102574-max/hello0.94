import Direct300.Schedule

namespace Direct300.S4767

def slice : Slice := ⟨16837066835, 16840436906, 55493881150, 55505525104, 11643954⟩

theorem bounds : slice.Valid ∧ slice.pages = 210630 := by decide +kernel

def plan : Schedule 16837066835 16840436906 55493881150 55505525104 :=
  .leaf slice bounds.1

end Direct300.S4767
