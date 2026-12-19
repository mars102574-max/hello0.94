import Direct300.Schedule

namespace Direct300.S4945

def slice : Slice := ⟨17436456343, 17439820992, 57566504146, 57578148096, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210291 := by decide +kernel

def plan : Schedule 17436456343 17439820992 57566504146 57578148096 :=
  .leaf slice bounds.1

end Direct300.S4945
