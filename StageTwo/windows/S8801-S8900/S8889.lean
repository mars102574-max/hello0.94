import Direct300.Schedule

namespace Direct300.S8889

def slice : Slice := ⟨30522567676, 30525847867, 103490240602, 103501884550, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205012 := by decide +kernel

def plan : Schedule 30522567676 30525847867 103490240602 103501884550 :=
  .leaf slice bounds.1

end Direct300.S8889
