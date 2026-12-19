import Direct300.Schedule

namespace Direct300.S4902

def slice : Slice := ⟨17291748100, 17295114038, 57065814323, 57077458269, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210372 := by decide +kernel

def plan : Schedule 17291748100 17295114038 57065814323 57077458269 :=
  .leaf slice bounds.1

end Direct300.S4902
