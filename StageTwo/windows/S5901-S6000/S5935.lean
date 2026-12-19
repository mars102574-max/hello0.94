import Direct300.Schedule

namespace Direct300.S5935

def slice : Slice := ⟨20753802456, 20757140371, 69094014058, 69105658007, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208620 := by decide +kernel

def plan : Schedule 20753802456 20757140371 69094014058 69105658007 :=
  .leaf slice bounds.1

end Direct300.S5935
