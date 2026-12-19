import Direct300.Schedule

namespace Direct300.S4299

def slice : Slice := ⟨15256314247, 15259699999, 50044436506, 50056081518, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211610 := by decide +kernel

def plan : Schedule 15256314247 15259699999 50044436506 50056081518 :=
  .leaf slice bounds.1

end Direct300.S4299
