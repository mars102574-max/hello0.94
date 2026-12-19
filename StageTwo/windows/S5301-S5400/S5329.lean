import Direct300.Schedule

namespace Direct300.S5329

def slice : Slice := ⟨18726345289, 18729698932, 62037780716, 62049424665, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209603 := by decide +kernel

def plan : Schedule 18726345289 18729698932 62037780716 62049424665 :=
  .leaf slice bounds.1

end Direct300.S5329
