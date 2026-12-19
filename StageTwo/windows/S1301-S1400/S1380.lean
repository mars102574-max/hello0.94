import Direct300.Schedule

namespace Direct300.S1380

def slice : Slice := ⟨5165162067, 5168726415, 16052653985, 16064298996, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222772 := by decide +kernel

def plan : Schedule 5165162067 5168726415 16052653985 16064298996 :=
  .leaf slice bounds.1

end Direct300.S1380
