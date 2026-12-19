import Direct300.Schedule

namespace Direct300.S8056

def slice : Slice := ⟨27784482790, 27787776861, 93790830749, 93802474694, 11643945⟩

theorem bounds : slice.Valid ∧ slice.pages = 205880 := by decide +kernel

def plan : Schedule 27784482790 27787776861 93790830749 93802474694 :=
  .leaf slice bounds.1

end Direct300.S8056
