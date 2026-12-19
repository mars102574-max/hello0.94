import Direct300.Schedule

namespace Direct300.S4910

def slice : Slice := ⟨17318674768, 17322040466, 57158965917, 57170609866, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210357 := by decide +kernel

def plan : Schedule 17318674768 17322040466 57158965917 57170609866 :=
  .leaf slice bounds.1

end Direct300.S4910
