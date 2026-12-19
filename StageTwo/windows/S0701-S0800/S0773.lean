import Direct300.Schedule

namespace Direct300.S0773

def slice : Slice := ⟨2976549852, 2980208393, 8989623023, 9001254994, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 228659 := by decide +kernel

def plan : Schedule 2976549852 2980208393 8989623023 9001254994 :=
  .leaf slice bounds.1

end Direct300.S0773
