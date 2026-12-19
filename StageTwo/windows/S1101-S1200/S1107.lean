import Direct300.Schedule

namespace Direct300.S1107

def slice : Slice := ⟨4187604876, 4191201983, 12874700874, 12886332846, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 224820 := by decide +kernel

def plan : Schedule 4187604876 4191201983 12874700874 12886332846 :=
  .leaf slice bounds.1

end Direct300.S1107
