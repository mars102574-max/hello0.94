import Direct300.Schedule

namespace Direct300.S8783

def slice : Slice := ⟨30174777363, 30178059240, 102255981966, 102267625913, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205118 := by decide +kernel

def plan : Schedule 30174777363 30178059240 102255981966 102267625913 :=
  .leaf slice bounds.1

end Direct300.S8783
