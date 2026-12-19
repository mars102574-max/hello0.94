import Direct300.Schedule

namespace Direct300.S8059

def slice : Slice := ⟨27794364952, 27797658972, 93825762594, 93837406546, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205877 := by decide +kernel

def plan : Schedule 27794364952 27797658972 93825762594 93837406546 :=
  .leaf slice bounds.1

end Direct300.S8059
