import Direct300.Schedule

namespace Direct300.S5323

def slice : Slice := ⟨18706222854, 18709576662, 61967917020, 61979560970, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209613 := by decide +kernel

def plan : Schedule 18706222854 18709576662 61967917020 61979560970 :=
  .leaf slice bounds.1

end Direct300.S5323
