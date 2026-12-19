import Direct300.Schedule

namespace Direct300.S4622

def slice : Slice := ⟨16348074123, 16351448775, 53805508486, 53817152439, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 210916 := by decide +kernel

def plan : Schedule 16348074123 16351448775 53805508486 53817152439 :=
  .leaf slice bounds.1

end Direct300.S4622
