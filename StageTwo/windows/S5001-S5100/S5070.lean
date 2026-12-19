import Direct300.Schedule

namespace Direct300.S5070

def slice : Slice := ⟨17856808167, 17860169134, 59021997823, 59033641771, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210061 := by decide +kernel

def plan : Schedule 17856808167 17860169134 59021997823 59033641771 :=
  .leaf slice bounds.1

end Direct300.S5070
