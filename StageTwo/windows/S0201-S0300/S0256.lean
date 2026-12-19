import Direct300.Schedule

namespace Direct300.S0256

def slice : Slice := ⟨1041614042, 1045484687, 2971763417, 2983423685, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 241916 := by decide +kernel

def plan : Schedule 1041614042 1045484687 2971763417 2983423685 :=
  .leaf slice bounds.1

end Direct300.S0256
