import Direct300.Schedule

namespace Direct300.S6463

def slice : Slice := ⟨22512919049, 22516244621, 75242019345, 75253663294, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207849 := by decide +kernel

def plan : Schedule 22512919049 22516244621 75242019345 75253663294 :=
  .leaf slice bounds.1

end Direct300.S6463
