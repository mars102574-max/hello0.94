import Direct300.Schedule

namespace Direct300.S1442

def slice : Slice := ⟨5385928702, 5389485799, 16774644573, 16786289580, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 222319 := by decide +kernel

def plan : Schedule 5385928702 5389485799 16774644573 16786289580 :=
  .leaf slice bounds.1

end Direct300.S1442
