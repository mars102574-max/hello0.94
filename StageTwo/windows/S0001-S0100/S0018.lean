import Direct300.Schedule

namespace Direct300.S0018

def slice : Slice := ⟨81838738, 86316977, 200356166, 212051600, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 279890 := by decide +kernel

def plan : Schedule 81838738 86316977 200356166 212051600 :=
  .leaf slice bounds.1

end Direct300.S0018
