import Direct300.Schedule

namespace Direct300.S5432

def slice : Slice := ⟨19071626890, 19074977726, 63237107508, 63248751455, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209428 := by decide +kernel

def plan : Schedule 19071626890 19074977726 63237107508 63248751455 :=
  .leaf slice bounds.1

end Direct300.S5432
