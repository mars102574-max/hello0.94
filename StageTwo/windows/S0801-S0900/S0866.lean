import Direct300.Schedule

namespace Direct300.S0866

def slice : Slice := ⟨3315871232, 3319510120, 10071396197, 10083028166, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227431 := by decide +kernel

def plan : Schedule 3315871232 3319510120 10071396197 10083028166 :=
  .leaf slice bounds.1

end Direct300.S0866
