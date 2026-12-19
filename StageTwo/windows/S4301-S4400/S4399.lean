import Direct300.Schedule

namespace Direct300.S4399

def slice : Slice := ⟨15594710078, 15598092088, 51208907771, 51220551720, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211376 := by decide +kernel

def plan : Schedule 15594710078 15598092088 51208907771 51220551720 :=
  .leaf slice bounds.1

end Direct300.S4399
