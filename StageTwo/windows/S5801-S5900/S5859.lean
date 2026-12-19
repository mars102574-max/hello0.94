import Direct300.Schedule

namespace Direct300.S5859

def slice : Slice := ⟨20500048891, 20503388681, 68209073903, 68220717853, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208737 := by decide +kernel

def plan : Schedule 20500048891 20503388681 68209073903 68220717853 :=
  .leaf slice bounds.1

end Direct300.S5859
