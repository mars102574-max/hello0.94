import Direct300.Schedule

namespace Direct300.S4081

def slice : Slice := ⟨14517374918, 14520768465, 47505824451, 47517469462, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212097 := by decide +kernel

def plan : Schedule 14517374918 14520768465 47505824451 47517469462 :=
  .leaf slice bounds.1

end Direct300.S4081
