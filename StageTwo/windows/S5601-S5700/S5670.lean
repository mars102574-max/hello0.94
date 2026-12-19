import Direct300.Schedule

namespace Direct300.S5670

def slice : Slice := ⟨19868377386, 19871721954, 66008367465, 66020011415, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209036 := by decide +kernel

def plan : Schedule 19868377386 19871721954 66008367465 66020011415 :=
  .leaf slice bounds.1

end Direct300.S5670
