import Direct300.Schedule

namespace Direct300.S4400

def slice : Slice := ⟨15598092088, 15601474064, 51220551720, 51232195669, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211374 := by decide +kernel

def plan : Schedule 15598092088 15601474064 51220551720 51232195669 :=
  .leaf slice bounds.1

end Direct300.S4400
