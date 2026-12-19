import Direct300.Schedule

namespace Direct300.S7104

def slice : Slice := ⟨24640186788, 24643498769, 82705790911, 82717434864, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206999 := by decide +kernel

def plan : Schedule 24640186788 24643498769 82705790911 82717434864 :=
  .leaf slice bounds.1

end Direct300.S7104
