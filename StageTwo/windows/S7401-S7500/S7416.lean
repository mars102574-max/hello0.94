import Direct300.Schedule

namespace Direct300.S7416

def slice : Slice := ⟨25672562040, 25675867879, 86338703126, 86350347079, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206615 := by decide +kernel

def plan : Schedule 25672562040 25675867879 86338703126 86350347079 :=
  .leaf slice bounds.1

end Direct300.S7416
