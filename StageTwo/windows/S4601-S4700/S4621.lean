import Direct300.Schedule

namespace Direct300.S4621

def slice : Slice := ⟨16344699440, 16348074123, 53793864537, 53805508486, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210918 := by decide +kernel

def plan : Schedule 16344699440 16348074123 53793864537 53805508486 :=
  .leaf slice bounds.1

end Direct300.S4621
