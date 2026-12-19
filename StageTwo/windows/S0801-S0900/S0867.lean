import Direct300.Schedule

namespace Direct300.S0867

def slice : Slice := ⟨3319510120, 3323148810, 10083028166, 10094660138, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 227419 := by decide +kernel

def plan : Schedule 3319510120 3323148810 10083028166 10094660138 :=
  .leaf slice bounds.1

end Direct300.S0867
