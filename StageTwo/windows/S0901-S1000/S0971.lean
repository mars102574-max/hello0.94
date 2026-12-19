import Direct300.Schedule

namespace Direct300.S0971

def slice : Slice := ⟨3696914318, 3700533615, 11292753008, 11304384978, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226207 := by decide +kernel

def plan : Schedule 3696914318 3700533615 11292753008 11304384978 :=
  .leaf slice bounds.1

end Direct300.S0971
