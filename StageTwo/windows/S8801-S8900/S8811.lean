import Direct300.Schedule

namespace Direct300.S8811

def slice : Slice := ⟨30266663891, 30269945321, 102582012546, 102593656496, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205090 := by decide +kernel

def plan : Schedule 30266663891 30269945321 102582012546 102593656496 :=
  .leaf slice bounds.1

end Direct300.S8811
