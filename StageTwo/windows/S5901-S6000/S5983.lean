import Direct300.Schedule

namespace Direct300.S5983

def slice : Slice := ⟨20913994846, 20917331591, 69652923628, 69664567579, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208547 := by decide +kernel

def plan : Schedule 20913994846 20917331591 69652923628 69664567579 :=
  .leaf slice bounds.1

end Direct300.S5983
