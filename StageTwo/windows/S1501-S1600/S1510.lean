import Direct300.Schedule

namespace Direct300.S1510

def slice : Slice := ⟨5627555581, 5631105108, 17566505213, 17578150220, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221846 := by decide +kernel

def plan : Schedule 5627555581 5631105108 17566505213 17578150220 :=
  .leaf slice bounds.1

end Direct300.S1510
