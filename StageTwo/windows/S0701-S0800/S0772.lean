import Direct300.Schedule

namespace Direct300.S0772

def slice : Slice := ⟨2972891086, 2976549852, 8977991053, 8989623023, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228673 := by decide +kernel

def plan : Schedule 2972891086 2976549852 8977991053 8989623023 :=
  .leaf slice bounds.1

end Direct300.S0772
