import Direct300.Schedule

namespace Direct300.S2911

def slice : Slice := ⟨10518627574, 10522072594, 33881163422, 33892808431, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215314 := by decide +kernel

def plan : Schedule 10518627574 10522072594 33881163422 33892808431 :=
  .leaf slice bounds.1

end Direct300.S2911
