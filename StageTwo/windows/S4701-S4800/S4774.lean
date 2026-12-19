import Direct300.Schedule

namespace Direct300.S4774

def slice : Slice := ⟨16860656674, 16864026526, 55575388798, 55587032746, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210616 := by decide +kernel

def plan : Schedule 16860656674 16864026526 55575388798 55587032746 :=
  .leaf slice bounds.1

end Direct300.S4774
