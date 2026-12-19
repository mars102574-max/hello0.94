import Direct300.Schedule

namespace Direct300.S8010

def slice : Slice := ⟨27632936436, 27636231319, 93255209073, 93266853022, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205931 := by decide +kernel

def plan : Schedule 27632936436 27636231319 93255209073 93266853022 :=
  .leaf slice bounds.1

end Direct300.S8010
