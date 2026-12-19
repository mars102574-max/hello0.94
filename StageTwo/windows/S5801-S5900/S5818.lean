import Direct300.Schedule

namespace Direct300.S5818

def slice : Slice := ⟨20363096072, 20366436884, 67731671976, 67743315926, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208801 := by decide +kernel

def plan : Schedule 20363096072 20366436884 67731671976 67743315926 :=
  .leaf slice bounds.1

end Direct300.S5818
