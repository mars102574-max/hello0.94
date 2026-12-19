import Direct300.Schedule

namespace Direct300.S8994

def slice : Slice := ⟨30866901855, 30870180398, 104712855290, 104724499240, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204909 := by decide +kernel

def plan : Schedule 30866901855 30870180398 104712855290 104724499240 :=
  .leaf slice bounds.1

end Direct300.S8994
