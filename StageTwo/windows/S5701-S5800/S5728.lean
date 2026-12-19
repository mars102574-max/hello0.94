import Direct300.Schedule

namespace Direct300.S5728

def slice : Slice := ⟨20062319935, 20065663019, 66683716529, 66695360481, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208943 := by decide +kernel

def plan : Schedule 20062319935 20065663019 66683716529 66695360481 :=
  .leaf slice bounds.1

end Direct300.S5728
