import Direct300.Schedule

namespace Direct300.S1350

def slice : Slice := ⟨5058175488, 5061743473, 15703303703, 15714948714, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223000 := by decide +kernel

def plan : Schedule 5058175488 5061743473 15703303703 15714948714 :=
  .leaf slice bounds.1

end Direct300.S1350
