import Direct300.Schedule

namespace Direct300.S7974

def slice : Slice := ⟨27514308838, 27517604360, 92836026894, 92847670846, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205971 := by decide +kernel

def plan : Schedule 27514308838 27517604360 92836026894 92847670846 :=
  .leaf slice bounds.1

end Direct300.S7974
