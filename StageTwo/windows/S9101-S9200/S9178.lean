import Direct300.Schedule

namespace Direct300.S9178

def slice : Slice := ⟨31469892890, 31473168592, 106855341981, 106866985929, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204732 := by decide +kernel

def plan : Schedule 31469892890 31473168592 106855341981 106866985929 :=
  .leaf slice bounds.1

end Direct300.S9178
