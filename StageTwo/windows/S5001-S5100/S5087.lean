import Direct300.Schedule

namespace Direct300.S5087

def slice : Slice := ⟨17913940664, 17917301138, 59219944963, 59231588911, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210030 := by decide +kernel

def plan : Schedule 17913940664 17917301138 59219944963 59231588911 :=
  .leaf slice bounds.1

end Direct300.S5087
