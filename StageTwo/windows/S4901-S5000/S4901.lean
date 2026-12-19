import Direct300.Schedule

namespace Direct300.S4901

def slice : Slice := ⟨17288382130, 17291748100, 57054170371, 57065814323, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210374 := by decide +kernel

def plan : Schedule 17288382130 17291748100 57054170371 57065814323 :=
  .leaf slice bounds.1

end Direct300.S4901
