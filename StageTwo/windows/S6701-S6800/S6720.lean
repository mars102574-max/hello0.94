import Direct300.Schedule

namespace Direct300.S6720

def slice : Slice := ⟨23366866845, 23370186799, 78234514342, 78246158291, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207498 := by decide +kernel

def plan : Schedule 23366866845 23370186799 78234514342 78246158291 :=
  .leaf slice bounds.1

end Direct300.S6720
