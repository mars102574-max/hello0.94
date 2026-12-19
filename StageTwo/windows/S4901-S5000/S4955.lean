import Direct300.Schedule

namespace Direct300.S4955

def slice : Slice := ⟨17470101491, 17473465842, 57682943641, 57694587590, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210272 := by decide +kernel

def plan : Schedule 17470101491 17473465842 57682943641 57694587590 :=
  .leaf slice bounds.1

end Direct300.S4955
