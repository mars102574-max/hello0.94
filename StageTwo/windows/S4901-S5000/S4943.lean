import Direct300.Schedule

namespace Direct300.S4943

def slice : Slice := ⟨17429726955, 17433091664, 57543216246, 57554860197, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210295 := by decide +kernel

def plan : Schedule 17429726955 17433091664 57543216246 57554860197 :=
  .leaf slice bounds.1

end Direct300.S4943
