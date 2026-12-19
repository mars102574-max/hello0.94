import Direct300.Schedule

namespace Direct300.S2523

def slice : Slice := ⟨9177742506, 9181209785, 29362899762, 29374544774, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216705 := by decide +kernel

def plan : Schedule 9177742506 9181209785 29362899762 29374544774 :=
  .leaf slice bounds.1

end Direct300.S2523
