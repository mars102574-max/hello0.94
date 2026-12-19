import Direct300.Schedule

namespace Direct300.S4969

def slice : Slice := ⟨17517199694, 17520563628, 57845958932, 57857602881, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210246 := by decide +kernel

def plan : Schedule 17517199694 17520563628 57845958932 57857602881 :=
  .leaf slice bounds.1

end Direct300.S4969
