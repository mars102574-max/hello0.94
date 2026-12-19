import Direct300.Schedule

namespace Direct300.S2593

def slice : Slice := ⟨9420303587, 9423766585, 30178050424, 30189695431, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216438 := by decide +kernel

def plan : Schedule 9420303587 9423766585 30178050424 30189695431 :=
  .leaf slice bounds.1

end Direct300.S2593
