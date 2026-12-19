import Direct300.Schedule

namespace Direct300.S8058

def slice : Slice := ⟨27791070916, 27794364952, 93814118646, 93825762594, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205878 := by decide +kernel

def plan : Schedule 27791070916 27794364952 93814118646 93825762594 :=
  .leaf slice bounds.1

end Direct300.S8058
