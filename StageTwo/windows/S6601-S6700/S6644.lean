import Direct300.Schedule

namespace Direct300.S6644

def slice : Slice := ⟨23114487456, 23117809047, 77349574185, 77361218136, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207600 := by decide +kernel

def plan : Schedule 23114487456 23117809047 77349574185 77361218136 :=
  .leaf slice bounds.1

end Direct300.S6644
