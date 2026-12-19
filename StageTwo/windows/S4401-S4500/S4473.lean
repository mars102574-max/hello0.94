import Direct300.Schedule

namespace Direct300.S4473

def slice : Slice := ⟨15844887801, 15848267325, 52070560025, 52082203974, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211221 := by decide +kernel

def plan : Schedule 15844887801 15848267325 52070560025 52082203974 :=
  .leaf slice bounds.1

end Direct300.S4473
