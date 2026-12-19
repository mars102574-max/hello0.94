import Direct300.Schedule

namespace Direct300.S4761

def slice : Slice := ⟨16816845763, 16820216019, 55424017457, 55435661404, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210641 := by decide +kernel

def plan : Schedule 16816845763 16820216019 55424017457 55435661404 :=
  .leaf slice bounds.1

end Direct300.S4761
