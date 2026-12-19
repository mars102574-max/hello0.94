import Direct300.Schedule

namespace Direct300.S4888

def slice : Slice := ⟨17244621786, 17247988147, 56902799030, 56914442977, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210398 := by decide +kernel

def plan : Schedule 17244621786 17247988147 56902799030 56914442977 :=
  .leaf slice bounds.1

end Direct300.S4888
