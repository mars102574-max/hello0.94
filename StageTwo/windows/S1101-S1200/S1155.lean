import Direct300.Schedule

namespace Direct300.S1155

def slice : Slice := ⟨4360097139, 4363687117, 13433035416, 13444667388, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 224374 := by decide +kernel

def plan : Schedule 4360097139 4363687117 13433035416 13444667388 :=
  .leaf slice bounds.1

end Direct300.S1155
