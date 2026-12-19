import Direct300.Schedule

namespace Direct300.S2230

def slice : Slice := ⟨8159036635, 8162523349, 25950912000, 25962557009, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217920 := by decide +kernel

def plan : Schedule 8159036635 8162523349 25950912000 25962557009 :=
  .leaf slice bounds.1

end Direct300.S2230
