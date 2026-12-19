import Direct300.Schedule

namespace Direct300.S5262

def slice : Slice := ⟨18501588223, 18504943722, 61257636109, 61269280056, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209719 := by decide +kernel

def plan : Schedule 18501588223 18504943722 61257636109 61269280056 :=
  .leaf slice bounds.1

end Direct300.S5262
