import Direct300.Schedule

namespace Direct300.S1735

def slice : Slice := ⟨6423600440, 6427127338, 20186632332, 20198277344, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220432 := by decide +kernel

def plan : Schedule 6423600440 6427127338 20186632332 20198277344 :=
  .leaf slice bounds.1

end Direct300.S1735
