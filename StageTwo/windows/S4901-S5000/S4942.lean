import Direct300.Schedule

namespace Direct300.S4942

def slice : Slice := ⟨17426362217, 17429726955, 57531572299, 57543216246, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210297 := by decide +kernel

def plan : Schedule 17426362217 17429726955 57531572299 57543216246 :=
  .leaf slice bounds.1

end Direct300.S4942
