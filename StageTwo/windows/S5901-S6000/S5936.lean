import Direct300.Schedule

namespace Direct300.S5936

def slice : Slice := ⟨20757140371, 20760478262, 69105658007, 69117301956, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208619 := by decide +kernel

def plan : Schedule 20757140371 20760478262 69105658007 69117301956 :=
  .leaf slice bounds.1

end Direct300.S5936
