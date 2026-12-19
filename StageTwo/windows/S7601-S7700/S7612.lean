import Direct300.Schedule

namespace Direct300.S7612

def slice : Slice := ⟨26320142194, 26323444315, 88620917213, 88632561161, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206383 := by decide +kernel

def plan : Schedule 26320142194 26323444315 88620917213 88632561161 :=
  .leaf slice bounds.1

end Direct300.S7612
