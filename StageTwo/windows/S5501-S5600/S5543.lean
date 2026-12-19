import Direct300.Schedule

namespace Direct300.S5543

def slice : Slice := ⟨19443406364, 19446754241, 64529585890, 64541229840, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209243 := by decide +kernel

def plan : Schedule 19443406364 19446754241 64529585890 64541229840 :=
  .leaf slice bounds.1

end Direct300.S5543
