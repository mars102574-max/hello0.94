import Direct300.Schedule

namespace Direct300.S2440

def slice : Slice := ⟨8889739410, 8893211934, 28396363980, 28408008989, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217033 := by decide +kernel

def plan : Schedule 8889739410 8893211934 28396363980 28408008989 :=
  .leaf slice bounds.1

end Direct300.S2440
