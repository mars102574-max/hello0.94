import Direct300.Schedule

namespace Direct300.S5238

def slice : Slice := ⟨18421047838, 18424404010, 60978181321, 60989825272, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209761 := by decide +kernel

def plan : Schedule 18421047838 18424404010 60978181321 60989825272 :=
  .leaf slice bounds.1

end Direct300.S5238
