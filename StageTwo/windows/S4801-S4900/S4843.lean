import Direct300.Schedule

namespace Direct300.S4843

def slice : Slice := ⟨17093104115, 17096471844, 56378821306, 56390465256, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210484 := by decide +kernel

def plan : Schedule 17093104115 17096471844 56378821306 56390465256 :=
  .leaf slice bounds.1

end Direct300.S4843
