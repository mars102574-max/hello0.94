import Direct300.Schedule

namespace Direct300.S2966

def slice : Slice := ⟨10708025340, 10711467468, 34521638941, 34533283948, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215133 := by decide +kernel

def plan : Schedule 10708025340 10711467468 34521638941 34533283948 :=
  .leaf slice bounds.1

end Direct300.S2966
