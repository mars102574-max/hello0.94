import Direct300.Schedule

namespace Direct300.S4830

def slice : Slice := ⟨17049320856, 17052688982, 56227449965, 56239093912, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210508 := by decide +kernel

def plan : Schedule 17049320856 17052688982 56227449965 56239093912 :=
  .leaf slice bounds.1

end Direct300.S4830
