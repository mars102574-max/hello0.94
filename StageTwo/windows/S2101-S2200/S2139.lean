import Direct300.Schedule

namespace Direct300.S2139

def slice : Slice := ⟨7841443949, 7844937272, 24891216141, 24902861154, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 218333 := by decide +kernel

def plan : Schedule 7841443949 7844937272 24891216141 24902861154 :=
  .leaf slice bounds.1

end Direct300.S2139
