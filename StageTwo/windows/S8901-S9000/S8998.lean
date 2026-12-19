import Direct300.Schedule

namespace Direct300.S8998

def slice : Slice := ⟨30880015932, 30883294412, 104759431088, 104771075037, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204905 := by decide +kernel

def plan : Schedule 30880015932 30883294412 104759431088 104771075037 :=
  .leaf slice bounds.1

end Direct300.S8998
