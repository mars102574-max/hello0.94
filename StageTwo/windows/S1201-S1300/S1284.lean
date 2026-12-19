import Direct300.Schedule

namespace Direct300.S1284

def slice : Slice := ⟨4822412272, 4825988577, 14934733083, 14946378091, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223520 := by decide +kernel

def plan : Schedule 4822412272 4825988577 14934733083 14946378091 :=
  .leaf slice bounds.1

end Direct300.S1284
