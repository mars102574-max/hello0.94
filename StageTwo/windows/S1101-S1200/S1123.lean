import Direct300.Schedule

namespace Direct300.S1123

def slice : Slice := ⟨4245140432, 4248735125, 13060812390, 13072444357, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 224669 := by decide +kernel

def plan : Schedule 4245140432 4248735125 13060812390 13072444357 :=
  .leaf slice bounds.1

end Direct300.S1123
