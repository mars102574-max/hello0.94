import Direct300.Schedule

namespace Direct300.S5263

def slice : Slice := ⟨18504943722, 18508299194, 61269280056, 61280924005, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209717 := by decide +kernel

def plan : Schedule 18504943722 18508299194 61269280056 61280924005 :=
  .leaf slice bounds.1

end Direct300.S5263
