import Direct300.Schedule

namespace Direct300.S8837

def slice : Slice := ⟨30351975894, 30355256910, 102884755234, 102896399182, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205064 := by decide +kernel

def plan : Schedule 30351975894 30355256910 102884755234 102896399182 :=
  .leaf slice bounds.1

end Direct300.S8837
