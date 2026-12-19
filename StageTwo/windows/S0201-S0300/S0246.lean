import Direct300.Schedule

namespace Direct300.S0246

def slice : Slice := ⟨1002865243, 1006743640, 2855160755, 2866821022, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 242400 := by decide +kernel

def plan : Schedule 1002865243 1006743640 2855160755 2866821022 :=
  .leaf slice bounds.1

end Direct300.S0246
