import Direct300.Schedule

namespace Direct300.S4082

def slice : Slice := ⟨14520768465, 14524161975, 47517469462, 47529114473, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212095 := by decide +kernel

def plan : Schedule 14520768465 14524161975 47517469462 47529114473 :=
  .leaf slice bounds.1

end Direct300.S4082
