import Direct300.Schedule

namespace Direct300.S1734

def slice : Slice := ⟨6420073450, 6423600440, 20174987325, 20186632332, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220437 := by decide +kernel

def plan : Schedule 6420073450 6423600440 20174987325 20186632332 :=
  .leaf slice bounds.1

end Direct300.S1734
