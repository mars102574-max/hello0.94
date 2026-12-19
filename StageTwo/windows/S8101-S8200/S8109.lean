import Direct300.Schedule

namespace Direct300.S8109

def slice : Slice := ⟨27959044427, 27962337570, 94407960066, 94419604015, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205822 := by decide +kernel

def plan : Schedule 27959044427 27962337570 94407960066 94419604015 :=
  .leaf slice bounds.1

end Direct300.S8109
