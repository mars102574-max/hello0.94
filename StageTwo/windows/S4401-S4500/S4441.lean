import Direct300.Schedule

namespace Direct300.S4441

def slice : Slice := ⟨15736725409, 15740106003, 51697953645, 51709597595, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211288 := by decide +kernel

def plan : Schedule 15736725409 15740106003 51697953645 51709597595 :=
  .leaf slice bounds.1

end Direct300.S4441
