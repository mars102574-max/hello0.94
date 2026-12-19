import Direct300.Schedule

namespace Direct300.S4666

def slice : Slice := ⟨16496528479, 16499901723, 54317842263, 54329486210, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210828 := by decide +kernel

def plan : Schedule 16496528479 16499901723 54317842263 54329486210 :=
  .leaf slice bounds.1

end Direct300.S4666
