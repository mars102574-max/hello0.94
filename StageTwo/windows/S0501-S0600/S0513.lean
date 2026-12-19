import Direct300.Schedule

namespace Direct300.S0513

def slice : Slice := ⟨2016549437, 2020280647, 5965310922, 5976942892, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233201 := by decide +kernel

def plan : Schedule 2016549437 2020280647 5965310922 5976942892 :=
  .leaf slice bounds.1

end Direct300.S0513
