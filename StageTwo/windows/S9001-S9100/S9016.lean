import Direct300.Schedule

namespace Direct300.S9016

def slice : Slice := ⟨30939026190, 30942304390, 104969022176, 104980666127, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204888 := by decide +kernel

def plan : Schedule 30939026190 30942304390 104969022176 104980666127 :=
  .leaf slice bounds.1

end Direct300.S9016
