import Direct300.Schedule

namespace Direct300.S6498

def slice : Slice := ⟨22629300806, 22632625598, 75649557574, 75661201522, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207800 := by decide +kernel

def plan : Schedule 22629300806 22632625598 75649557574 75661201522 :=
  .leaf slice bounds.1

end Direct300.S6498
