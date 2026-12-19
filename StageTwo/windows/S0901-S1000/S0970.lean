import Direct300.Schedule

namespace Direct300.S0970

def slice : Slice := ⟨3693294846, 3696914318, 11281121038, 11292753008, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226217 := by decide +kernel

def plan : Schedule 3693294846 3696914318 11281121038 11292753008 :=
  .leaf slice bounds.1

end Direct300.S0970
