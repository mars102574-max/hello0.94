import Direct300.Schedule

namespace Direct300.S2524

def slice : Slice := ⟨9181209785, 9184677001, 29374544774, 29386189781, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216701 := by decide +kernel

def plan : Schedule 9181209785 9184677001 29374544774 29386189781 :=
  .leaf slice bounds.1

end Direct300.S2524
