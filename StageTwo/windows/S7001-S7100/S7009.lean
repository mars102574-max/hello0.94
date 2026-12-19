import Direct300.Schedule

namespace Direct300.S7009

def slice : Slice := ⟨24325456343, 24328770251, 81599615721, 81611259668, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207120 := by decide +kernel

def plan : Schedule 24325456343 24328770251 81599615721 81611259668 :=
  .leaf slice bounds.1

end Direct300.S7009
