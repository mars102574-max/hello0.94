import Direct300.Schedule

namespace Direct300.S2956

def slice : Slice := ⟨10673601189, 10677043839, 34405188847, 34416833856, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215166 := by decide +kernel

def plan : Schedule 10673601189 10677043839 34405188847 34416833856 :=
  .leaf slice bounds.1

end Direct300.S2956
