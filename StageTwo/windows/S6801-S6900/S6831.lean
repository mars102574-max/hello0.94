import Direct300.Schedule

namespace Direct300.S6831

def slice : Slice := ⟨23735251839, 23738569438, 79526992725, 79538636674, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207350 := by decide +kernel

def plan : Schedule 23735251839 23738569438 79526992725 79538636674 :=
  .leaf slice bounds.1

end Direct300.S6831
