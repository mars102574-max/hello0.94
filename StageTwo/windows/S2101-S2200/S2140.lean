import Direct300.Schedule

namespace Direct300.S2140

def slice : Slice := ⟨7844937272, 7848430519, 24902861154, 24914506160, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 218328 := by decide +kernel

def plan : Schedule 7844937272 7848430519 24902861154 24914506160 :=
  .leaf slice bounds.1

end Direct300.S2140
