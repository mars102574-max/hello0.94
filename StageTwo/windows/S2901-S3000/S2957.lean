import Direct300.Schedule

namespace Direct300.S2957

def slice : Slice := ⟨10677043839, 10680486436, 34416833856, 34428478863, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215163 := by decide +kernel

def plan : Schedule 10677043839 10680486436 34416833856 34428478863 :=
  .leaf slice bounds.1

end Direct300.S2957
