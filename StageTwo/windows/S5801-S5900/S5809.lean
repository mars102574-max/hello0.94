import Direct300.Schedule

namespace Direct300.S5809

def slice : Slice := ⟨20333027638, 20336368675, 67626876432, 67638520380, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208815 := by decide +kernel

def plan : Schedule 20333027638 20336368675 67626876432 67638520380 :=
  .leaf slice bounds.1

end Direct300.S5809
