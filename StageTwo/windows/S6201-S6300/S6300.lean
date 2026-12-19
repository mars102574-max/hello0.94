import Direct300.Schedule

namespace Direct300.S6300

def slice : Slice := ⟨21970549622, 21973878885, 73344055589, 73355699542, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 208079 := by decide +kernel

def plan : Schedule 21970549622 21973878885 73344055589 73355699542 :=
  .leaf slice bounds.1

end Direct300.S6300
