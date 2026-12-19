import Direct300.Schedule

namespace Direct300.S4165

def slice : Slice := ⟨14802305518, 14805696009, 48484005243, 48495650255, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211906 := by decide +kernel

def plan : Schedule 14802305518 14805696009 48484005243 48495650255 :=
  .leaf slice bounds.1

end Direct300.S4165
