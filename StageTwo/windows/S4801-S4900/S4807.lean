import Direct300.Schedule

namespace Direct300.S4807

def slice : Slice := ⟨16971845475, 16975214308, 55959639126, 55971283076, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210553 := by decide +kernel

def plan : Schedule 16971845475 16975214308 55959639126 55971283076 :=
  .leaf slice bounds.1

end Direct300.S4807
