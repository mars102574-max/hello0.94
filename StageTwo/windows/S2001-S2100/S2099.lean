import Direct300.Schedule

namespace Direct300.S2099

def slice : Slice := ⟨7701649728, 7705146052, 24425415767, 24437060774, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218521 := by decide +kernel

def plan : Schedule 7701649728 7705146052 24425415767 24437060774 :=
  .leaf slice bounds.1

end Direct300.S2099
