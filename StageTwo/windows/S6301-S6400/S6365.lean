import Direct300.Schedule

namespace Direct300.S6365

def slice : Slice := ⟨22186904086, 22190231864, 74100912301, 74112556250, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207987 := by decide +kernel

def plan : Schedule 22186904086 22190231864 74100912301 74112556250 :=
  .leaf slice bounds.1

end Direct300.S6365
