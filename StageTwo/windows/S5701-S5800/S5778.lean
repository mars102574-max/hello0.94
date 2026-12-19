import Direct300.Schedule

namespace Direct300.S5778

def slice : Slice := ⟨20229443022, 20232784839, 67265914001, 67277557951, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208864 := by decide +kernel

def plan : Schedule 20229443022 20232784839 67265914001 67277557951 :=
  .leaf slice bounds.1

end Direct300.S5778
