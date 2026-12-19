import Direct300.Schedule

namespace Direct300.S1119

def slice : Slice := ⟨4230760160, 4234355453, 13014284511, 13025916481, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224706 := by decide +kernel

def plan : Schedule 4230760160 4234355453 13014284511 13025916481 :=
  .leaf slice bounds.1

end Direct300.S1119
