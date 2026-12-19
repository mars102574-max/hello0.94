import Direct300.Schedule

namespace Direct300.S4982

def slice : Slice := ⟨17560928526, 17564292075, 57997330273, 58008974224, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210222 := by decide +kernel

def plan : Schedule 17560928526 17564292075 57997330273 58008974224 :=
  .leaf slice bounds.1

end Direct300.S4982
