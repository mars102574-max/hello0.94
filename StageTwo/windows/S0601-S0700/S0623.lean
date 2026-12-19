import Direct300.Schedule

namespace Direct300.S0623

def slice : Slice := ⟨2425019472, 2428715904, 7244827580, 7256459550, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231027 := by decide +kernel

def plan : Schedule 2425019472 2428715904 7244827580 7256459550 :=
  .leaf slice bounds.1

end Direct300.S0623
