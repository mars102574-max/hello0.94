import Direct300.Schedule

namespace Direct300.S7008

def slice : Slice := ⟨24322142414, 24325456343, 81587971770, 81599615721, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207121 := by decide +kernel

def plan : Schedule 24322142414 24325456343 81587971770 81599615721 :=
  .leaf slice bounds.1

end Direct300.S7008
