import Direct300.Schedule

namespace Direct300.S8607

def slice : Slice := ⟨29596915679, 29600200406, 100206646869, 100218290819, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205296 := by decide +kernel

def plan : Schedule 29596915679 29600200406 100206646869 100218290819 :=
  .leaf slice bounds.1

end Direct300.S8607
