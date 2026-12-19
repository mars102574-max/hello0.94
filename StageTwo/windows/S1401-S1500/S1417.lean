import Direct300.Schedule

namespace Direct300.S1417

def slice : Slice := ⟨5296963912, 5300523891, 16483519336, 16495164344, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222499 := by decide +kernel

def plan : Schedule 5296963912 5300523891 16483519336 16495164344 :=
  .leaf slice bounds.1

end Direct300.S1417
