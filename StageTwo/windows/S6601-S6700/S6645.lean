import Direct300.Schedule

namespace Direct300.S6645

def slice : Slice := ⟨23117809047, 23121130616, 77361218136, 77372862086, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207599 := by decide +kernel

def plan : Schedule 23117809047 23121130616 77361218136 77372862086 :=
  .leaf slice bounds.1

end Direct300.S6645
