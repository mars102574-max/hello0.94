import Direct300.Schedule

namespace Direct300.S4886

def slice : Slice := ⟨17237888972, 17241255394, 56879511131, 56891155080, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210402 := by decide +kernel

def plan : Schedule 17237888972 17241255394 56879511131 56891155080 :=
  .leaf slice bounds.1

end Direct300.S4886
