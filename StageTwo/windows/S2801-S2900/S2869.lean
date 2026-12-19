import Direct300.Schedule

namespace Direct300.S2869

def slice : Slice := ⟨10373888504, 10377335773, 33392073024, 33403718034, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215455 := by decide +kernel

def plan : Schedule 10373888504 10377335773 33392073024 33403718034 :=
  .leaf slice bounds.1

end Direct300.S2869
