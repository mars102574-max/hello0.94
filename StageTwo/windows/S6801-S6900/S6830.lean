import Direct300.Schedule

namespace Direct300.S6830

def slice : Slice := ⟨23731934219, 23735251839, 79515348776, 79526992725, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207352 := by decide +kernel

def plan : Schedule 23731934219 23735251839 79515348776 79526992725 :=
  .leaf slice bounds.1

end Direct300.S6830
