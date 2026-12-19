import Direct300.Schedule

namespace Direct300.S1106

def slice : Slice := ⟨4184007618, 4187604876, 12863068907, 12874700874, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 224829 := by decide +kernel

def plan : Schedule 4184007618 4187604876 12863068907 12874700874 :=
  .leaf slice bounds.1

end Direct300.S1106
