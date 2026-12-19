import Direct300.Schedule

namespace Direct300.S0893

def slice : Slice := ⟨3414052224, 3417685836, 10385459378, 10397091348, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227101 := by decide +kernel

def plan : Schedule 3414052224 3417685836 10385459378 10397091348 :=
  .leaf slice bounds.1

end Direct300.S0893
