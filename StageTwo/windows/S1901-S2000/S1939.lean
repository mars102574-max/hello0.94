import Direct300.Schedule

namespace Direct300.S1939

def slice : Slice := ⟨7141232931, 7144741919, 22562214259, 22573859265, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 219312 := by decide +kernel

def plan : Schedule 7141232931 7144741919 22562214259 22573859265 :=
  .leaf slice bounds.1

end Direct300.S1939
