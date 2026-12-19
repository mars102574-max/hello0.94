import Direct300.Schedule

namespace Direct300.S2156

def slice : Slice := ⟨7900820351, 7904312415, 25089181304, 25100826311, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218254 := by decide +kernel

def plan : Schedule 7900820351 7904312415 25089181304 25100826311 :=
  .leaf slice bounds.1

end Direct300.S2156
