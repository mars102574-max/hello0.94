import Direct300.Schedule

namespace Direct300.S7871

def slice : Slice := ⟨27174774430, 27178071796, 91636700107, 91648344057, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206086 := by decide +kernel

def plan : Schedule 27174774430 27178071796 91636700107 91648344057 :=
  .leaf slice bounds.1

end Direct300.S7871
