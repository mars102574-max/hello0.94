import Direct300.Schedule

namespace Direct300.S4944

def slice : Slice := ⟨17433091664, 17436456343, 57554860197, 57566504146, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210293 := by decide +kernel

def plan : Schedule 17433091664 17436456343 57554860197 57566504146 :=
  .leaf slice bounds.1

end Direct300.S4944
