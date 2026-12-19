import Direct300.Schedule

namespace Direct300.S5962

def slice : Slice := ⟨20843917588, 20847254843, 69408400693, 69420044640, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208579 := by decide +kernel

def plan : Schedule 20843917588 20847254843 69408400693 69420044640 :=
  .leaf slice bounds.1

end Direct300.S5962
