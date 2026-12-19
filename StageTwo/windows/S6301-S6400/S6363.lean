import Direct300.Schedule

namespace Direct300.S6363

def slice : Slice := ⟨22180248462, 22183576285, 74077624404, 74089268352, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207989 := by decide +kernel

def plan : Schedule 22180248462 22183576285 74077624404 74089268352 :=
  .leaf slice bounds.1

end Direct300.S6363
