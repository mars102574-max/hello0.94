import Direct300.Schedule

namespace Direct300.S5324

def slice : Slice := ⟨18709576662, 18712930443, 61979560970, 61991204921, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209612 := by decide +kernel

def plan : Schedule 18709576662 18712930443 61979560970 61991204921 :=
  .leaf slice bounds.1

end Direct300.S5324
