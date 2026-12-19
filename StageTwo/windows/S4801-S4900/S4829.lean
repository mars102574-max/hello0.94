import Direct300.Schedule

namespace Direct300.S4829

def slice : Slice := ⟨17045952699, 17049320856, 56215806016, 56227449965, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210510 := by decide +kernel

def plan : Schedule 17045952699 17049320856 56215806016 56227449965 :=
  .leaf slice bounds.1

end Direct300.S4829
