import Direct300.Schedule

namespace Direct300.S9167

def slice : Slice := ⟨31433859151, 31437135022, 106727258535, 106738902485, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204742 := by decide +kernel

def plan : Schedule 31433859151 31437135022 106727258535 106738902485 :=
  .leaf slice bounds.1

end Direct300.S9167
