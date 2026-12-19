import Direct300.Schedule

namespace Direct300.S2157

def slice : Slice := ⟨7904312415, 7907804407, 25100826311, 25112471324, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 218250 := by decide +kernel

def plan : Schedule 7904312415 7907804407 25100826311 25112471324 :=
  .leaf slice bounds.1

end Direct300.S2157
