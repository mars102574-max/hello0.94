import Direct300.Schedule

namespace Direct300.S0530

def slice : Slice := ⟨2079932664, 2083657994, 6163054406, 6174686377, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 232834 := by decide +kernel

def plan : Schedule 2079932664 2083657994 6163054406 6174686377 :=
  .leaf slice bounds.1

end Direct300.S0530
