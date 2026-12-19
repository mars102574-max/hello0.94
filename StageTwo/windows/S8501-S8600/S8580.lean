import Direct300.Schedule

namespace Direct300.S8580

def slice : Slice := ⟨29508221867, 29511507036, 99892260235, 99903904184, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205324 := by decide +kernel

def plan : Schedule 29508221867 29511507036 99892260235 99903904184 :=
  .leaf slice bounds.1

end Direct300.S8580
