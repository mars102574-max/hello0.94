import Direct300.Schedule

namespace Direct300.S6253

def slice : Slice := ⟨21814048339, 21817378685, 72796789967, 72808433918, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208147 := by decide +kernel

def plan : Schedule 21814048339 21817378685 72796789967 72808433918 :=
  .leaf slice bounds.1

end Direct300.S6253
