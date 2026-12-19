import Direct300.Schedule

namespace Direct300.S8043

def slice : Slice := ⟨27741658254, 27744952555, 93639459404, 93651103354, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205894 := by decide +kernel

def plan : Schedule 27741658254 27744952555 93639459404 93651103354 :=
  .leaf slice bounds.1

end Direct300.S8043
