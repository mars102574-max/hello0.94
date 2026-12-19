import Direct300.Schedule

namespace Direct300.S4750

def slice : Slice := ⟨16779770885, 16783141484, 55295934011, 55307577960, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210663 := by decide +kernel

def plan : Schedule 16779770885 16783141484 55295934011 55307577960 :=
  .leaf slice bounds.1

end Direct300.S4750
