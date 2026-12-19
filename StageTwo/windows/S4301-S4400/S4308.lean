import Direct300.Schedule

namespace Direct300.S4308

def slice : Slice := ⟨15286784757, 15290170196, 50149241593, 50160886603, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211590 := by decide +kernel

def plan : Schedule 15286784757 15290170196 50149241593 50160886603 :=
  .leaf slice bounds.1

end Direct300.S4308
