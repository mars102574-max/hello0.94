import Direct300.Schedule

namespace Direct300.S6663

def slice : Slice := ⟨23177593978, 23180915158, 77570809225, 77582453176, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207574 := by decide +kernel

def plan : Schedule 23177593978 23180915158 77570809225 77582453176 :=
  .leaf slice bounds.1

end Direct300.S6663
