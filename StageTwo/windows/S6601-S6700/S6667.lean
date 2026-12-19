import Direct300.Schedule

namespace Direct300.S6667

def slice : Slice := ⟨23190878567, 23194199660, 77617385023, 77629028971, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207569 := by decide +kernel

def plan : Schedule 23190878567 23194199660 77617385023 77629028971 :=
  .leaf slice bounds.1

end Direct300.S6667
