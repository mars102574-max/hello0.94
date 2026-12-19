import Direct300.Schedule

namespace Direct300.S0892

def slice : Slice := ⟨3410418420, 3414052224, 10373827409, 10385459378, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227113 := by decide +kernel

def plan : Schedule 3410418420 3414052224 10373827409 10385459378 :=
  .leaf slice bounds.1

end Direct300.S0892
