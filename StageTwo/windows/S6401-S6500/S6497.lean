import Direct300.Schedule

namespace Direct300.S6497

def slice : Slice := ⟨22625975991, 22629300806, 75637913625, 75649557574, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207801 := by decide +kernel

def plan : Schedule 22625975991 22629300806 75637913625 75649557574 :=
  .leaf slice bounds.1

end Direct300.S6497
