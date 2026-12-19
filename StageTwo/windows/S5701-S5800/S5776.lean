import Direct300.Schedule

namespace Direct300.S5776

def slice : Slice := ⟨20222759313, 20226101180, 67242626102, 67254270051, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208867 := by decide +kernel

def plan : Schedule 20222759313 20226101180 67242626102 67254270051 :=
  .leaf slice bounds.1

end Direct300.S5776
