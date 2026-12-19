import Direct300.Schedule

namespace Direct300.S6643

def slice : Slice := ⟨23111165844, 23114487456, 77337930237, 77349574185, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207601 := by decide +kernel

def plan : Schedule 23111165844 23114487456 77337930237 77349574185 :=
  .leaf slice bounds.1

end Direct300.S6643
